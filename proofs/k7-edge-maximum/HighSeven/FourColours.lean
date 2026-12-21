import HighSeven.Returns

/-! ## Hyper.Walk -/

section
/-!
# The walk (v3 note A-019 §1, via A-014 §4)

Starting from a low split, repeatedly move the hole to a low vertex of the mark on the other side.
The walk records the splits it has left (`WRec`) and the vertices of the marks it has seen
(`Tch`, "touched").  Each step either reaches a mark all of whose non-hole vertices are new
(`fresh_step`: the number of untouched vertices drops) or returns to a mark already left
(`hit_case`: this produces `RetInput E`).

* `Inv`: the invariant of the walk.
* `hit_case`: a returning step gives `RetInput E`.
* `fresh_step`: a non-returning step preserves `Inv` and touches a new vertex.
* `retInput_of_inv`: the invariant gives `RetInput E`.
* `exists_retInput`: `RetInput E` holds as soon as some vertex is removable.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

/-- Two pairs with the same first vertex that are equal have the same second vertex. -/
theorem pair_right_eq {u a b : V} (h : ({u, a} : Finset V) = {u, b}) (ha : a ≠ u) : a = b := by
  have hmem : a ∈ ({u, b} : Finset V) := h ▸ (by simp)
  rcases mem_insert.mp hmem with h' | h'
  · exact absurd h' ha
  · exact mem_singleton.mp h'

/-- A vertex of the mark other than the hole lies in the side. -/
theorem mem_of_smark_ne {x : V} {A : Finset V} {u : V} (hu : u ∈ smark E x A) (hne : u ≠ x) :
    u ∈ A :=
  (mem_insert.mp (smark_subset hu)).resolve_left hne

/-- A pair inside a set. -/
theorem pair_subset_of_mem {X : Finset V} {a b : V} (ha : a ∈ X) (hb : b ∈ X) :
    ({a, b} : Finset V) ⊆ X := by
  intro y hy
  rcases mem_insert.mp hy with h | h
  · exact h ▸ ha
  · exact mem_singleton.mp h ▸ hb

/-- A split the walk has left: hole, sides, and the low neighbour of the hole on the mark of `A`. -/
structure WRec (V : Type*) where
  x : V
  A : Finset V
  B : Finset V
  z : V

/-- The mark of a record without its hole. -/
noncomputable def kset (E : Finset (Finset V)) (r : WRec V) : Finset V :=
  (smark E r.x r.A).erase r.x

theorem mem_kset {r : WRec V} {u : V} : u ∈ kset E r ↔ u ≠ r.x ∧ u ∈ smark E r.x r.A :=
  mem_erase

/-- A low split together with a low neighbour `z` of its hole on the mark of the side `A`. -/
structure Cur (E : Finset (Finset V)) (x : V) (A B : Finset V) (z : V) : Prop where
  hl : LowSplit E x A B
  zS : z ∈ smark E x A
  zlow : Low E z
  zx : z ≠ x
  edge : ({x, z} : Finset V) ∈ E

/-- What the walk knows about a record `r`, relative to the current split `(x, A, B)`. -/
structure RInv (E : Finset (Finset V)) (x : V) (A B Tch : Finset V) (r : WRec V) : Prop where
  ok : Cur E r.x r.A r.B r.z
  i1 : kset E r ⊆ Tch
  i2 : (kset E r ⊆ A ∧ ∀ e ∈ E, e ⊆ A → (∃ u ∈ e, u ∈ kset E r) → e ⊆ kset E r) ∨
    (kset E r ⊆ B ∧ ∀ e ∈ E, e ⊆ B → (∃ u ∈ e, u ∈ kset E r) → e ⊆ kset E r)
  i3 : ∀ u, u ∉ Tch → ((kset E r ⊆ A ∧ u ∈ B) ∨ (kset E r ⊆ B ∧ u ∈ A)) → u ∈ r.B
  i4 : kset E r ⊆ B → x ∈ r.B
  i5 : Disjoint (kset E r) (smark E x A)

/-- The invariant of the walk. -/
structure Inv (E : Finset (Finset V)) (x : V) (A B : Finset V) (z : V) (Tch : Finset V)
    (hist : List (WRec V)) : Prop where
  cur : Cur E x A B z
  sub : smark E x A ⊆ Tch
  i0 : ∀ w ∈ Tch, w ∈ smark E x A ∨ ∃ r ∈ hist, w ∈ kset E r
  recs : ∀ r ∈ hist, RInv E x A B Tch r

/-- **Returning step.**  If the mark on the side `B` of the current split meets the mark of a
record lying in `B` and closed there, and the current hole is on the far side of that record, the
record's split and the current hole form a `RetInput`. -/
theorem hit_case (hC : Ctx E) {x : V} {A B : Finset V} (hl : LowSplit E x A B) {r : WRec V}
    (hok : Cur E r.x r.A r.B r.z) (hKB : kset E r ⊆ B)
    (hclB : ∀ e ∈ E, e ⊆ B → (∃ u ∈ e, u ∈ kset E r) → e ⊆ kset E r) (hxrB : x ∈ r.B)
    {w : V} (hwT : w ∈ smark E x B) (hwK : w ∈ kset E r) : RetInput E := by
  have hTr := hok.hl.tight hC
  have hTB := hl.symm.tight hC
  have hwfr := hC.wf_side (insert r.x r.A)
  have hFr := hok.hl.1.1.not_hcol_side hC.ncol
  have hoptr := hok.hl.1.sideOpt hC hTr
  have hKS : kset E r ⊆ smark E r.x r.A := erase_subset _ _
  have hrxK : r.x ∉ kset E r := fun h => (mem_kset.mp h).1 rfl
  have hrxS : r.x ∈ smark E r.x r.A := self_mem_smark hC hok.hl.1
  -- both neighbours of the record's hole lie in `I = T ∩ K r`
  have hI : ∀ a, ({r.x, a} : Finset V) ∈ inside E (insert r.x r.A) → a ≠ r.x →
      a ∈ smark E x B ∩ kset E r := by
    intro a ha hah
    refine mark_both_nbrs hwfr hFr hoptr hrxS (I := smark E x B ∩ kset E r)
      (fun u hu => hKS (mem_inter.mp hu).2) (fun h => hrxK (mem_inter.mp h).2)
      ⟨w, mem_inter.mpr ⟨hwT, hwK⟩⟩ ?_ ha hah
    rintro e he hrxe ⟨u, hue, hu⟩
    obtain ⟨heE, heA⟩ := mem_inside.mp he
    obtain ⟨huT, huK⟩ := mem_inter.mp hu
    have h1 : e ⊆ smark E r.x r.A := smark_closed hC hok.hl.1 hTr heE heA hue (hKS huK)
    have h2 : e ⊆ kset E r := fun y hy =>
      mem_kset.mpr ⟨fun h : y = r.x => hrxe (h ▸ hy), h1 hy⟩
    have h3 : e ⊆ insert x B := fun y hy => mem_insert_of_mem (hKB (h2 hy))
    have h4 : e ⊆ smark E x B := smark_closed hC hl.1.symm hTB heE h3 hue huT
    exact fun y hy => mem_inter.mpr ⟨h4 hy, h2 hy⟩
  have hedge : ({r.x, r.z} : Finset V) ∈ inside E (insert r.x r.A) :=
    mem_inside.mpr ⟨hok.edge, pair_subset_of_mem (mem_insert_self _ _) (smark_subset hok.zS)⟩
  -- the other neighbour of the record's hole
  have hz' : ∃ z', z' ∈ smark E r.x r.A ∧ z' ≠ r.x ∧ z' ≠ r.z ∧
      ({r.x, z'} : Finset V) ∈ inside E (insert r.x r.A) := by
    obtain ⟨p, q, hpq, hp, hq, hpS, hqS, hpe, hqe, hall⟩ := markOf_pair hwfr hFr hoptr hrxS
    rcases hall _ hedge (mem_insert_self _ _) with h | h
    · have hzp : r.z = p := pair_right_eq h hok.zx
      exact ⟨q, hqS, hq, fun h' => hpq (hzp.symm.trans h'.symm), hqe⟩
    · have hzq : r.z = q := pair_right_eq h hok.zx
      exact ⟨p, hpS, hp, fun h' => hpq (h'.trans hzq), hpe⟩
  -- a vertex of `I` adjacent to the record's hole is adjacent to the current hole
  have hclaim : ∀ u, u ∈ smark E x B ∩ kset E r → ({r.x, u} : Finset V) ∈ E →
      ({x, u} : Finset V) ∈ E := by
    intro u hu hrxu
    obtain ⟨huT, huK⟩ := mem_inter.mp hu
    by_contra hno
    obtain ⟨a, b, hab, hau, hbu, -, -, hae, hbe, -⟩ :=
      markOf_pair (hC.wf_side (insert x B)) (hl.1.symm.1.not_hcol_side hC.ncol)
        (hl.1.symm.sideOpt hC hTB) huT
    have huB : u ∈ B := hKB huK
    have aux : ∀ c, ({u, c} : Finset V) ∈ inside E (insert x B) →
        c ∈ kset E r ∧ ({u, c} : Finset V) ∈ inside E (insert r.x r.A) := by
      intro c hce
      obtain ⟨hceE, hcesub⟩ := mem_inside.mp hce
      have hcx : c ≠ x := by
        intro hcx
        refine hno ?_
        rw [pair_comm, ← hcx]
        exact hceE
      have hcB : c ∈ B := (mem_insert.mp (hcesub (by simp))).resolve_left hcx
      have hK := hclB _ hceE (pair_subset_of_mem huB hcB) ⟨u, by simp, huK⟩
      exact ⟨hK (by simp), mem_inside.mpr ⟨hceE, fun y hy => smark_subset (hKS (hK hy))⟩⟩
    obtain ⟨haK, haF⟩ := aux a hae
    obtain ⟨hbK, hbF⟩ := aux b hbe
    have hrF : ({r.x, u} : Finset V) ∈ inside E (insert r.x r.A) :=
      mem_inside.mpr ⟨hrxu, pair_subset_of_mem (mem_insert_self _ _) (smark_subset (hKS huK))⟩
    have hnot : ∀ c, c ∈ kset E r → ({u, c} : Finset V) ≠ {r.x, u} := by
      intro c hc h
      have hmem : r.x ∈ ({u, c} : Finset V) := h ▸ (by simp)
      rcases mem_insert.mp hmem with h' | h'
      · exact hrxK (h' ▸ huK)
      · exact hrxK (mem_singleton.mp h' ▸ hc)
    rcases three_edges (smark_hdeg hC hok.hl.1 hTr (hKS huK)).le haF hbF hrF
      (by simp) (by simp) (by simp) with h | h | h
    · exact hab (pair_right_eq h hau)
    · exact hnot a haK h
    · exact hnot b hbK h
  obtain ⟨z', hz'S, hz'x, hz'z, hz'e⟩ := hz'
  exact ⟨r.x, r.A, r.B, r.z, z', x, hok.hl, hok.zS, hok.zlow, hok.zx, hok.edge, hz'S, hz'x, hz'z,
    (mem_inside.mp hz'e).1, hl.low, hxrB, hclaim _ (hI r.z hedge hok.zx) hok.edge,
    hclaim _ (hI z' hz'e hz'x) (mem_inside.mp hz'e).1⟩

/-- **Non-returning step.**  If no vertex of the mark on the side `B` other than the hole is
touched, the hole moves to a low vertex of that mark; the invariant survives and the new hole is a
newly touched vertex. -/
theorem fresh_step (hC : Ctx E) {x : V} {A B : Finset V} {z : V} {Tch : Finset V}
    {hist : List (WRec V)} (hinv : Inv E x A B z Tch hist)
    (hfresh : ∀ w ∈ smark E x B, w ≠ x → w ∉ Tch) :
    ∃ x' z', x' ∈ verts E ∧ x' ∉ Tch ∧ x' ∈ smark E x B ∧
      Inv E x' ((insert x B).erase x') A z' (Tch ∪ smark E x B) (⟨x, A, B, z⟩ :: hist) := by
  have hl := hinv.cur.hl
  have hT := hl.tight hC
  have hTB := hl.symm.tight hC
  have hxA : x ∉ A := hl.1.1.notMem_left
  have hdis : Disjoint A B := hl.1.1.2.2.1
  have hxS : x ∈ smark E x A := self_mem_smark hC hl.1
  have hxT : x ∈ smark E x B := self_mem_smark hC hl.1.symm
  have hpick : ∃ x' z', x' ∈ smark E x B ∧ z' ∈ smark E x B ∧ Low E x' ∧ Low E z' ∧ z' ≠ x' ∧
      ({x', z'} : Finset V) ∈ E ∧ x' ≠ x := by
    obtain ⟨u, v, hu, hv, hlu, hlv, huv, he⟩ := exists_low_edge hC hl.1.symm hTB
    by_cases hux : u = x
    · exact ⟨v, u, hv, hu, hlv, hlu, huv, by rw [pair_comm]; exact he,
        fun h => huv (hux.trans h.symm)⟩
    · exact ⟨u, v, hu, hv, hlu, hlv, huv.symm, he, hux⟩
  obtain ⟨x', z', hx'T, hz'T, hx'low, hz'low, hz'x', he', hx'x⟩ := hpick
  have hx'B : x' ∈ B := mem_of_smark_ne hx'T hx'x
  have hx'Tch : x' ∉ Tch := hfresh x' hx'T hx'x
  have hl' : LowSplit E x' ((insert x B).erase x') A :=
    LowSplit.of_smark hC hl.1.symm hTB hx'T hx'low.2
  have hS' : smark E x' ((insert x B).erase x') = smark E x B := smark_move_eq (smark_subset hx'T)
  have hA'B : ∀ u, u ∈ (insert x B).erase x' → u ≠ x → u ∈ B := fun u hu hux =>
    (mem_insert.mp (mem_erase.mp hu).2).resolve_left hux
  have hBA' : ∀ u, u ∈ B → u ≠ x' → u ∈ (insert x B).erase x' := fun u hu hux =>
    mem_erase.mpr ⟨hux, mem_insert_of_mem hu⟩
  refine ⟨x', z', hl'.1.1.1, hx'Tch, hx'T,
    ⟨hl', by rw [hS']; exact hz'T, hz'low, hz'x', he'⟩, ?_, ?_, ?_⟩
  · rw [hS']
    exact subset_union_right
  · intro w hw
    rw [hS']
    rcases mem_union.mp hw with hw | hw
    · rcases hinv.i0 w hw with h | ⟨r, hr, h⟩
      · by_cases hwx : w = x
        · exact Or.inl (hwx ▸ hxT)
        · exact Or.inr ⟨⟨x, A, B, z⟩, List.mem_cons_self, mem_kset.mpr ⟨hwx, h⟩⟩
      · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, h⟩
    · exact Or.inl hw
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · -- the record just made
      have hKA : kset E (⟨x, A, B, z⟩ : WRec V) ⊆ A := fun u hu =>
        mem_of_smark_ne (mem_kset.mp hu).2 (mem_kset.mp hu).1
      refine ⟨hinv.cur, fun u hu => mem_union_left _ (hinv.sub (mem_kset.mp hu).2),
        Or.inr ⟨hKA, ?_⟩, ?_, fun _ => hx'B, ?_⟩
      · rintro e he heA ⟨u, hue, hu⟩ y hy
        have hsub := smark_closed hC hl.1 hT he (fun y hy => mem_insert_of_mem (heA hy)) hue
          (mem_kset.mp hu).2
        exact mem_kset.mpr ⟨fun h : y = x => hxA (h ▸ heA hy), hsub hy⟩
      · intro u hu hcase
        rcases hcase with ⟨hK, -⟩ | ⟨-, huA'⟩
        · have hzK : z ∈ kset E (⟨x, A, B, z⟩ : WRec V) :=
            mem_kset.mpr ⟨hinv.cur.zx, hinv.cur.zS⟩
          exact absurd (hA'B z (hK hzK) hinv.cur.zx) (disjoint_left.mp hdis (hKA hzK))
        · exact hA'B u huA' (fun h : u = x => hu (mem_union_left _ (hinv.sub (h ▸ hxS))))
      · rw [hS', disjoint_left]
        intro u hu huT
        exact disjoint_left.mp hdis (hKA hu) (mem_of_smark_ne huT (mem_kset.mp hu).1)
    · -- an older record
      have hR := hinv.recs r hr
      have hxK : x ∉ kset E r := fun h => disjoint_left.mp hR.i5 h hxS
      have hKT : ∀ u, u ∈ kset E r → u ∉ smark E x B := fun u hu huT =>
        hfresh u huT (fun h : u = x => hxK (h ▸ hu)) (hR.i1 hu)
      have hx'K : x' ∉ kset E r := fun h => hx'Tch (hR.i1 h)
      refine ⟨hR.ok, fun u hu => mem_union_left _ (hR.i1 hu), ?_, ?_, ?_, ?_⟩
      · rcases hR.i2 with ⟨hA, hclA⟩ | ⟨hB, hclB⟩
        · exact Or.inr ⟨hA, hclA⟩
        · refine Or.inl ⟨fun u hu => hBA' u (hB hu) (fun h : u = x' => hx'K (h ▸ hu)), ?_⟩
          rintro e he heA' ⟨u, hue, hu⟩
          by_cases hxe : x ∈ e
          · have hsub := smark_closed hC hl.1.symm hTB he
              (fun y hy => (mem_erase.mp (heA' hy)).2) hxe hxT
            exact absurd (hsub hue) (hKT u hu)
          · exact hclB e he (fun y hy => hA'B y (heA' hy) (fun h : y = x => hxe (h ▸ hy)))
              ⟨u, hue, hu⟩
      · intro u hu hcase
        have huTch : u ∉ Tch := fun h => hu (mem_union_left _ h)
        rcases hcase with ⟨hK, huA⟩ | ⟨hK, huA'⟩
        · exact hR.i3 u huTch
            (Or.inr ⟨fun y hy => hA'B y (hK hy) (fun h : y = x => hxK (h ▸ hy)), huA⟩)
        · exact hR.i3 u huTch
            (Or.inl ⟨hK, hA'B u huA' (fun h : u = x => huTch (hinv.sub (h ▸ hxS)))⟩)
      · intro hK
        exact hR.i3 x' hx'Tch (Or.inl ⟨hK, hx'B⟩)
      · rw [hS', disjoint_left]
        exact hKT

/-- The invariant of the walk gives a `RetInput`, by induction on the number of untouched
vertices. -/
theorem retInput_of_inv (hC : Ctx E) (n : ℕ) :
    ∀ (x : V) (A B : Finset V) (z : V) (Tch : Finset V) (hist : List (WRec V)),
      ((verts E) \ Tch).card = n → Inv E x A B z Tch hist → RetInput E := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x A B z Tch hist hn hinv
    by_cases hhit : ∃ w ∈ smark E x B, w ≠ x ∧ w ∈ Tch
    · obtain ⟨w, hwT, hwx, hwTch⟩ := hhit
      have hl := hinv.cur.hl
      have hwB : w ∈ B := mem_of_smark_ne hwT hwx
      have hdis : Disjoint A B := hl.1.1.2.2.1
      rcases hinv.i0 w hwTch with h | ⟨r, hr, hwK⟩
      · exact absurd hwB (disjoint_left.mp hdis (mem_of_smark_ne h hwx))
      · have hR := hinv.recs r hr
        rcases hR.i2 with ⟨hA, -⟩ | ⟨hB, hclB⟩
        · exact absurd hwB (disjoint_left.mp hdis (hA hwK))
        · exact hit_case hC hl hR.ok hB hclB (hR.i4 hB) hwT hwK
    · push Not at hhit
      obtain ⟨x', z', hx'V, hx'T, hx'S, hinv'⟩ := fresh_step hC hinv hhit
      refine ih _ ?_ _ _ _ _ _ _ rfl hinv'
      rw [← hn]
      refine card_lt_card ((ssubset_iff_of_subset ?_).mpr
        ⟨x', mem_sdiff.mpr ⟨hx'V, hx'T⟩, fun h => (mem_sdiff.mp h).2 (mem_union_right _ hx'S)⟩)
      exact sdiff_subset_sdiff (Subset.refl _) subset_union_left

/-- **The walk.**  If some vertex is removable, there are a low split `(x, A, B)`, the two
neighbours `z, z'` of `x` on the mark of `A` with `z` low, and a low vertex of `B` adjacent to
both. -/
theorem exists_retInput (hC : Ctx E) (hrem : ∃ v, Rem E 4 v) : RetInput E := by
  obtain ⟨v₀, hv₀⟩ := hrem
  obtain ⟨h, A₀, B₀, ho₀⟩ := exists_optSplit hC.wf hC.ncol hv₀
  have key : ∃ A B, OptSplit E h A B ∧ hdeg (inside E (insert h A)) h = 2 := by
    have h1 := ho₀.1.two_le_side hC.wf hC.ncol
    have h2 := ho₀.1.symm.two_le_side hC.wf hC.ncol
    have h3 := ho₀.1.side_add_le hC.wf
    have h4 := hC.deg5 h ho₀.1.rem
    by_cases ha : hdeg (inside E (insert h A₀)) h = 2
    · exact ⟨A₀, B₀, ho₀, ha⟩
    · exact ⟨B₀, A₀, ho₀.symm, by omega⟩
  obtain ⟨A, B, ho, hT⟩ := key
  obtain ⟨u, v, hu, hv, hlu, hlv, huv, he⟩ := exists_low_edge hC ho hT
  have hl : LowSplit E u ((insert h A).erase u) B := LowSplit.of_smark hC ho hT hu hlu.2
  have hS : smark E u ((insert h A).erase u) = smark E h A := smark_move_eq (smark_subset hu)
  refine retInput_of_inv hC _ u _ B v (smark E h A) [] rfl
    ⟨⟨hl, by rw [hS]; exact hv, hlv, huv.symm, he⟩, by rw [hS], ?_, ?_⟩
  · intro w hw
    rw [hS]
    exact Or.inl hw
  · intro r hr
    exact absurd hr List.not_mem_nil

end BK9.Hyper

end

/-! ## Hyper.Returning -/

section
/-!
# The returning argument (v3 note A-019 §1, via A-014 §4)

`k5minus_of_retInput`: the output of the walk (`RetInput`) yields an ordinary five-clique or a
`K₅` minus an edge on three lows and two removable vertices of degree five.

Helpers:

* `pair_right_inj'`, `pair_sub`, `card_five`, `oclique_five`: bookkeeping for pairs and five-sets.
* `smark_pair`: the two neighbours of a mark vertex at a low split, in terms of `E`.
* `smark_other`: given one neighbour of a mark vertex inside its side, the other one.
* `ret_cross` (Lemma N): a low `w` on the mark of `A` adjacent to a neighbour `y ∈ B` of the hole
  is adjacent to the other neighbour `y' ∈ B` of the hole.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

theorem pair_right_inj' {u a b : V} (h : ({u, a} : Finset V) = {u, b}) (ha : a ≠ u) : a = b := by
  have hm : a ∈ ({u, b} : Finset V) := by
    rw [← h]
    simp
  rcases mem_insert.mp hm with h' | h'
  · exact absurd h' ha
  · exact mem_singleton.mp h'

theorem pair_sub {a b : V} {X : Finset V} (ha : a ∈ X) (hb : b ∈ X) :
    ({a, b} : Finset V) ⊆ X := by
  intro v hv
  rcases mem_insert.mp hv with h | h
  · rw [h]
    exact ha
  · rw [mem_singleton.mp h]
    exact hb

theorem card_five {a b c d e : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c, d, e} : Finset V).card = 5 := by
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_insert_of_notMem, card_singleton]
  all_goals simp [*]

theorem oclique_five {a b c d e : V} (hab : ({a, b} : Finset V) ∈ E)
    (hac : ({a, c} : Finset V) ∈ E) (had : ({a, d} : Finset V) ∈ E)
    (hae : ({a, e} : Finset V) ∈ E) (hbc : ({b, c} : Finset V) ∈ E)
    (hbd : ({b, d} : Finset V) ∈ E) (hbe : ({b, e} : Finset V) ∈ E)
    (hcd : ({c, d} : Finset V) ∈ E) (hce : ({c, e} : Finset V) ∈ E)
    (hde : ({d, e} : Finset V) ∈ E) : OClique E {a, b, c, d, e} := by
  intro u hu v hv hne
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl hne
      | assumption
      | rwa [pair_comm]

variable {x : V} {A B : Finset V}

/-- The two neighbours of a mark vertex at a low split, with edges stated in `E`. -/
theorem smark_pair (hC : Ctx E) (hl : LowSplit E x A B) {u : V} (hu : u ∈ smark E x A) :
    ∃ a b, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ a ∈ smark E x A ∧ b ∈ smark E x A ∧
      ({u, a} : Finset V) ∈ E ∧ ({u, b} : Finset V) ∈ E ∧
      ∀ c, ({u, c} : Finset V) ∈ E → c ∈ insert x A → c = a ∨ c = b := by
  obtain ⟨a, b, hab, hau, hbu, ha, hb, hea, heb, hall⟩ :=
    markOf_pair (hC.wf_side _) (hl.1.1.not_hcol_side hC.ncol) (hl.1.sideOpt hC (hl.tight hC)) hu
  refine ⟨a, b, hab, hau, hbu, ha, hb, (mem_inside.mp hea).1, (mem_inside.mp heb).1,
    fun c hc hcA => ?_⟩
  rcases hall _ (mem_inside.mpr ⟨hc, pair_sub (smark_subset hu) hcA⟩) (by simp) with h | h
  · exact Or.inl (pair_right_inj' h.symm hau).symm
  · exact Or.inr (pair_right_inj' h.symm hbu).symm

/-- Given one neighbour `a` of a mark vertex `u` inside its side, the other neighbour. -/
theorem smark_other (hC : Ctx E) (hl : LowSplit E x A B) {u a : V} (hu : u ∈ smark E x A)
    (ha : ({u, a} : Finset V) ∈ E) (haA : a ∈ insert x A) :
    ∃ b, b ≠ a ∧ b ≠ u ∧ b ∈ smark E x A ∧ ({u, b} : Finset V) ∈ E ∧
      ∀ c, ({u, c} : Finset V) ∈ E → c ∈ insert x A → c = a ∨ c = b := by
  obtain ⟨p, q, hpq, hpu, hqu, hp, hq, hep, heq, hall⟩ := smark_pair hC hl hu
  rcases hall a ha haA with h | h
  · refine ⟨q, fun hqa => hpq (h.symm.trans hqa.symm), hqu, hq, heq, fun c hc hcA => ?_⟩
    rw [h]
    exact hall c hc hcA
  · refine ⟨p, fun hpa => hpq (hpa.trans h), hpu, hp, hep, fun c hc hcA => ?_⟩
    rw [h]
    exact (hall c hc hcA).symm

/-- **Lemma N.**  A low vertex `w` of the mark of `A`, adjacent to a neighbour `y ∈ B` of the
hole, is adjacent to every other neighbour `y' ∈ B` of the hole. -/
theorem ret_cross (hC : Ctx E) (hl : LowSplit E x A B) {w y y' : V} (hw : w ∈ smark E x A)
    (hwl : Low E w) (hwx : w ≠ x) (hy : y ∈ B) (hyw : ({y, w} : Finset V) ∈ E)
    (hxy : ({x, y} : Finset V) ∈ E) (hy' : y' ∈ B)
    (hxy' : ({x, y'} : Finset V) ∈ E) : ({w, y'} : Finset V) ∈ E := by
  have hdis : Disjoint A B := hl.1.1.2.2.1
  have hxB : x ∉ B := hl.1.1.notMem_right
  have hwA : w ∈ A := (mem_insert.mp (smark_subset hw)).resolve_left hwx
  have hwB : w ∉ B := fun h => disjoint_left.mp hdis hwA h
  have hyA : y ∉ A := fun h => disjoint_left.mp hdis h hy
  have hyx : y ≠ x := fun h : y = x => hxB (h ▸ hy)
  have hy'x : y' ≠ x := fun h : y' = x => hxB (h ▸ hy')
  have hyw' : y ≠ w := fun h : y = w => hwB (h ▸ hy)
  have hlB : LowSplit E x B A := hl.symm
  have hlw : LowSplit E w ((insert x A).erase w) B :=
    LowSplit.of_smark hC hl.1 (hl.tight hC) hw hwl.2
  have hlw' : LowSplit E w B ((insert x A).erase w) := hlw.symm
  have hyTw : y ∈ smark E w B := by
    rcases hlw.nbr hC (by rwa [pair_comm]) hyw' with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hyx h'
      · exact hyA h'
    · exact h.2
  have hyT : y ∈ smark E x B := by
    rcases hl.nbr hC hxy hyx with h | h
    · exact absurd h.1 hyA
    · exact h.2
  have hy'T : y' ∈ smark E x B := by
    rcases hl.nbr hC hxy' hy'x with h | h
    · exact absurd h.1 (fun h' => disjoint_left.mp hdis h' hy')
    · exact h.2
  have hy'I : y' ∈ (smark E x B).erase x ∩ (smark E w B).erase w := by
    refine mark_both_nbrs (F := inside E (insert x B)) (h := x) (hC.wf_side _)
      (hlB.1.1.not_hcol_side hC.ncol) (hlB.1.sideOpt hC (hlB.tight hC))
      (self_mem_smark hC hlB.1) ?_ ?_ ⟨y, ?_⟩ ?_
      (mem_inside.mpr ⟨hxy', pair_sub (mem_insert_self _ _) (mem_insert_of_mem hy')⟩) hy'x
    · exact fun v hv => (mem_erase.mp (mem_inter.mp hv).1).2
    · exact fun h => (mem_erase.mp (mem_inter.mp h).1).1 rfl
    · exact mem_inter.mpr ⟨mem_erase.mpr ⟨hyx, hyT⟩, mem_erase.mpr ⟨hyw', hyTw⟩⟩
    · rintro e he hxe ⟨u, hue, hu⟩ v hv
      obtain ⟨heE, heB⟩ := mem_inside.mp he
      have huT : u ∈ smark E x B := (mem_erase.mp (mem_inter.mp hu).1).2
      have huTw : u ∈ smark E w B := (mem_erase.mp (mem_inter.mp hu).2).2
      have heB₀ : ∀ t ∈ e, t ∈ B := fun t ht =>
        (mem_insert.mp (heB ht)).resolve_left (fun h : t = x => hxe (h ▸ ht))
      have hvB : v ∈ B := heB₀ v hv
      have heB' : e ⊆ insert w B := fun t ht => mem_insert_of_mem (heB₀ t ht)
      exact mem_inter.mpr
        ⟨mem_erase.mpr ⟨fun h : v = x => hxB (h ▸ hvB),
          smark_closed hC hlB.1 (hlB.tight hC) heE heB hue huT hv⟩,
        mem_erase.mpr ⟨fun h : v = w => hwB (h ▸ hvB),
          smark_closed hC hlw'.1 (hlw'.tight hC) heE heB' hue huTw hv⟩⟩
  have hy'Tw : y' ∈ smark E w B := (mem_erase.mp (mem_inter.mp hy'I).2).2
  obtain ⟨a, b, hab, -, -, ha, hb, hea, heb, -⟩ := smark_pair hC hlw' hy'Tw
  by_cases haw : a = w
  · rw [pair_comm, ← haw]
    exact hea
  by_cases hbw : b = w
  · rw [pair_comm, ← hbw]
    exact heb
  exfalso
  have haB : a ∈ B := (mem_insert.mp (smark_subset ha)).resolve_left haw
  have hbB : b ∈ B := (mem_insert.mp (smark_subset hb)).resolve_left hbw
  obtain ⟨r, -, -, -, -, hall⟩ := smark_other hC hlB hy'T (a := x)
    (by rwa [pair_comm]) (mem_insert_self _ _)
  have h1 := (hall a hea (mem_insert_of_mem haB)).resolve_left (fun h : a = x => hxB (h ▸ haB))
  have h2 := (hall b heb (mem_insert_of_mem hbB)).resolve_left (fun h : b = x => hxB (h ▸ hbB))
  exact hab (h1.trans h2.symm)

/-- **The returning argument.**  The output of the walk gives an ordinary five-clique or a `K₅`
minus an edge on three lows and two removable vertices of degree five. -/
theorem k5minus_of_retInput (hC : Ctx E) (h : RetInput E) :
    (∃ Q : Finset V, Q.card = 5 ∧ OClique E Q) ∨ ∃ l₁ l₂ l₃ p q, K5Minus E l₁ l₂ l₃ p q := by
  obtain ⟨x, A, B, z, z', y, hl, hz, hzl, hzx, hxz, hz', hz'x, hz'z, hxz', hyl, hyB, hyz, hyz'⟩ := h
  have hdis : Disjoint A B := hl.1.1.2.2.1
  have hxA : x ∉ A := hl.1.1.notMem_left
  have hxB : x ∉ B := hl.1.1.notMem_right
  have hzA : z ∈ A := (mem_insert.mp (smark_subset hz)).resolve_left hzx
  have hz'A : z' ∈ A := (mem_insert.mp (smark_subset hz')).resolve_left hz'x
  have hzB : z ∉ B := fun h => disjoint_left.mp hdis hzA h
  have hz'B : z' ∉ B := fun h => disjoint_left.mp hdis hz'A h
  have hyA : y ∉ A := fun h => disjoint_left.mp hdis h hyB
  have hyx : y ≠ x := fun h : y = x => hxB (h ▸ hyB)
  have hyz_ne : y ≠ z := fun h : y = z => hzB (h ▸ hyB)
  have hyz'_ne : y ≠ z' := fun h : y = z' => hz'B (h ▸ hyB)
  have hlB : LowSplit E x B A := hl.symm
  have hxS : x ∈ smark E x A := self_mem_smark hC hl.1
  have hxT : x ∈ smark E x B := self_mem_smark hC hlB.1
  -- Step 1: move the hole to `z`
  have hl1 : LowSplit E z ((insert x A).erase z) B :=
    LowSplit.of_smark hC hl.1 (hl.tight hC) hz hzl.2
  have hl1' : LowSplit E z B ((insert x A).erase z) := hl1.symm
  have hy1 : y ∈ smark E z B := by
    rcases hl1.nbr hC (by rwa [pair_comm]) hyz_ne with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hyx h'
      · exact hyA h'
    · exact h.2
  -- Step 2: move the hole to `y`
  have hl2 : LowSplit E y ((insert z B).erase y) ((insert x A).erase z) :=
    LowSplit.of_smark hC hl1'.1 (hl1'.tight hC) hy1 hyl.2
  have hl2' : LowSplit E y ((insert x A).erase z) ((insert z B).erase y) := hl2.symm
  have hz'2 : z' ∈ smark E y ((insert x A).erase z) := by
    rcases hl2.nbr hC hyz' hyz'_ne.symm with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hz'z h'
      · exact hz'B h'
    · exact h.2
  have hxA1 : x ∈ (insert x A).erase z := mem_erase.mpr ⟨hzx.symm, mem_insert_self _ _⟩
  have hz'A1 : z' ∈ (insert x A).erase z := mem_erase.mpr ⟨hz'z, mem_insert_of_mem hz'A⟩
  have hz'x_edge : ({z', x} : Finset V) ∈ E := by
    rwa [pair_comm]
  have hzz' : ({z, z'} : Finset V) ∈ E := by
    obtain ⟨b, hbx, -, hbS, hb, -⟩ := smark_other hC hl hz' (a := x) hz'x_edge
      (mem_insert_self _ _)
    obtain ⟨r, -, -, -, -, hall⟩ := smark_other hC hl2' hz'2 (a := y)
      (by rwa [pair_comm]) (mem_insert_self _ _)
    have hr : x = r := (hall x hz'x_edge (mem_insert_of_mem hxA1)).resolve_left hyx.symm
    by_cases hbz : b = z
    · rw [pair_comm, ← hbz]
      exact hb
    · exfalso
      have hbA : b ∈ A := (mem_insert.mp (smark_subset hbS)).resolve_left hbx
      have hbA1 : b ∈ (insert x A).erase z := mem_erase.mpr ⟨hbz, smark_subset hbS⟩
      rcases hall b hb (mem_insert_of_mem hbA1) with h | h
      · exact hyA (h ▸ hbA)
      · exact hbx (h.trans hr.symm)
  have hx2 : x ∈ smark E y ((insert x A).erase z) :=
    smark_closed hC hl2'.1 (hl2'.tight hC) hz'x_edge
      (pair_sub (mem_insert_of_mem hz'A1) (mem_insert_of_mem hxA1)) (by simp) hz'2 (by simp)
  have hxy : ({x, y} : Finset V) ∈ E := by
    obtain ⟨b, hbz', -, hbT, hb, -⟩ := smark_other hC hl2' hx2 (a := z') hxz'
      (mem_insert_of_mem hz'A1)
    rcases mem_insert.mp (smark_subset hbT) with h | h
    · rw [← h]
      exact hb
    · exfalso
      obtain ⟨hbz, hbxA⟩ := mem_erase.mp h
      obtain ⟨r, -, -, -, -, hall⟩ := smark_other hC hl hxS (a := z) hxz
        (mem_insert_of_mem hzA)
      have hr : z' = r := (hall z' hxz' (mem_insert_of_mem hz'A)).resolve_left hz'z
      rcases hall b hb hbxA with h' | h'
      · exact hbz h'
      · exact hbz' (h'.trans hr.symm)
  -- Step 3: the other neighbour `y'` of `x` on the side `B`
  obtain ⟨y', hy'y, hy'x, hy'T, hxy', -⟩ := smark_other hC hlB hxT (a := y) hxy
    (mem_insert_of_mem hyB)
  have hy'B : y' ∈ B := (mem_insert.mp (smark_subset hy'T)).resolve_left hy'x
  have hy'A : y' ∉ A := fun h => disjoint_left.mp hdis h hy'B
  have hy'z : y' ≠ z := fun h : y' = z => hzB (h ▸ hy'B)
  have hy'z' : y' ≠ z' := fun h : y' = z' => hz'B (h ▸ hy'B)
  have hy'x_edge : ({y', x} : Finset V) ∈ E := by
    rw [pair_comm]
    exact hxy'
  have hzy' : ({z, y'} : Finset V) ∈ E :=
    ret_cross hC hl hz hzl hzx hyB hyz hxy hy'B hxy'
  -- Step 4: move the hole back to `x`
  have hl3 : LowSplit E x ((insert y ((insert x A).erase z)).erase x) ((insert z B).erase y) :=
    LowSplit.of_smark hC hl2'.1 (hl2'.tight hC) hx2 hl.2
  have hl3' : LowSplit E x ((insert z B).erase y) ((insert y ((insert x A).erase z)).erase x) :=
    hl3.symm
  have hy'3 : y' ∈ smark E x ((insert z B).erase y) := by
    rcases hl3.nbr hC hxy' hy'x with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hy'y h'
      · rcases mem_insert.mp (mem_erase.mp h').2 with h'' | h''
        · exact hy'x h''
        · exact hy'A h''
    · exact h.2
  have hyy' : ({y, y'} : Finset V) ∈ E := by
    obtain ⟨w, hwx, -, hwT, hw, -⟩ := smark_other hC hlB hy'T (a := x) hy'x_edge
      (mem_insert_self _ _)
    have hwB : w ∈ B := (mem_insert.mp (smark_subset hwT)).resolve_left hwx
    by_cases hwy : w = y
    · rw [pair_comm, ← hwy]
      exact hw
    · exfalso
      obtain ⟨r, -, -, -, -, hall⟩ := smark_other hC hl3' hy'3 (a := x) hy'x_edge
        (mem_insert_self _ _)
      have hzB2 : z ∈ (insert z B).erase y := mem_erase.mpr ⟨hyz_ne.symm, mem_insert_self _ _⟩
      have hr : z = r :=
        (hall z (by rwa [pair_comm]) (mem_insert_of_mem hzB2)).resolve_left hzx
      have hwB2 : w ∈ (insert z B).erase y := mem_erase.mpr ⟨hwy, mem_insert_of_mem hwB⟩
      rcases hall w hw (mem_insert_of_mem hwB2) with h | h
      · exact hwx h
      · have hwz : w = z := h.trans hr.symm
        exact hzB (hwz ▸ hwB)
  -- Step 5
  have hz'rem : Rem E 4 z' := rem_of_mem_smark hC hl.1 (hl.tight hC) hz'
  have hy'rem : Rem E 4 y' := rem_of_mem_smark hC hlB.1 (hlB.tight hC) hy'T
  have hclique : ({z', y'} : Finset V) ∈ E → ∃ Q : Finset V, Q.card = 5 ∧ OClique E Q := by
    intro hz'y'
    refine ⟨{x, z, z', y, y'}, ?_, ?_⟩
    · exact card_five hzx.symm hz'x.symm hyx.symm hy'x.symm hz'z.symm hyz_ne.symm hy'z.symm
        hyz'_ne.symm hy'z'.symm hy'y.symm
    · exact oclique_five hxz hxz' hxy hxy' hzz' (by rwa [pair_comm]) hzy'
        (by rwa [pair_comm]) hz'y' hyy'
  rcases hdeg_of_mem_smark hC hl.1 (hl.tight hC) hz' with hz4 | hz5
  · exact Or.inl (hclique (ret_cross hC hl hz' ⟨hz'rem, hz4⟩ hz'x hyB hyz' hxy hy'B hxy'))
  rcases hdeg_of_mem_smark hC hlB.1 (hlB.tight hC) hy'T with hy4 | hy5
  · refine Or.inl (hclique ?_)
    have hl4 : LowSplit E y' ((insert x B).erase y') A :=
      LowSplit.of_smark hC hlB.1 (hlB.tight hC) hy'T hy4
    have hl4' : LowSplit E y' A ((insert x B).erase y') := hl4.symm
    have hz4' : z ∈ smark E y' A := by
      rcases hl4.nbr hC (by rwa [pair_comm]) hy'z.symm with h | h
      · exfalso
        rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
        · exact hzx h'
        · exact hzB h'
      · exact h.2
    have hz'4 : z' ∈ smark E y' A :=
      smark_closed hC hl4'.1 (hl4'.tight hC) hzz'
        (pair_sub (mem_insert_of_mem hzA) (mem_insert_of_mem hz'A)) (by simp) hz4' (by simp)
    obtain ⟨a, b, hab, -, -, ha, hb, hea, heb, -⟩ := smark_pair hC hl4' hz'4
    by_cases hay : a = y'
    · rw [← hay]
      exact hea
    by_cases hby : b = y'
    · rw [← hby]
      exact heb
    exfalso
    have haA : a ∈ A := (mem_insert.mp (smark_subset ha)).resolve_left hay
    have hbA : b ∈ A := (mem_insert.mp (smark_subset hb)).resolve_left hby
    obtain ⟨r, -, -, -, -, hall⟩ := smark_other hC hl hz' (a := x) hz'x_edge
      (mem_insert_self _ _)
    have h1 := (hall a hea (mem_insert_of_mem haA)).resolve_left (fun h : a = x => hxA (h ▸ haA))
    have h2 := (hall b heb (mem_insert_of_mem hbA)).resolve_left (fun h : b = x => hxA (h ▸ hbA))
    exact hab (h1.trans h2.symm)
  · exact Or.inr ⟨x, z, y, z', y', hl.low, hzl, hyl, hz'rem, hz5, hy'rem, hy5, hy'z'.symm,
      hxz, hxy, by rwa [pair_comm], hxz', hzz', hyz', hxy', hzy', hyy'⟩

end BK9.Hyper

end

/-! ## Hyper.O5 -/

section
/-!
# The graph O₅ as a component of a hypergraph (v3 note A-019)

`O₅` has nine vertices: a triangle `t₁ t₂ t₃`, two non-adjacent vertices `x, y` each joined to the
whole triangle, and a four-clique `f₁ f₂ g₁ g₂` with `x` joined to `f₁, f₂` and `y` to `g₁, g₂`.
It has 19 edges, needs five colours, and loses that property when any vertex is deleted.

`IsO5 E …` says these 19 two-element sets are edges of `E` and no other edge of `E` meets the nine
vertices: the nine vertices form a component consisting solely of ordinary edges.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- The 19 edges of `O₅`. -/
def o5Edges (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) : Finset (Finset V) :=
  {{t₁, t₂}, {t₁, t₃}, {t₂, t₃}, {x, t₁}, {x, t₂}, {x, t₃}, {y, t₁}, {y, t₂}, {y, t₃},
    {f₁, f₂}, {f₁, g₁}, {f₁, g₂}, {f₂, g₁}, {f₂, g₂}, {g₁, g₂},
    {x, f₁}, {x, f₂}, {y, g₁}, {y, g₂}}

/-- The nine vertices of `O₅`. -/
def o5Verts (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) : Finset V := {t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂}

/-- The nine vertices are distinct, the 19 edges are edges of `E`, and every edge of `E` meeting
the nine vertices is one of the 19. -/
structure IsO5 (E : Finset (Finset V)) (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) : Prop where
  nodup : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup
  sub : o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ ⊆ E
  comp : ∀ e ∈ E, (∃ u ∈ e, u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) →
    e ∈ o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂

/-- `E` has an `O₅` component. -/
def HasO5 (E : Finset (Finset V)) : Prop :=
  ∃ t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂

/-- `E` has an ordinary five-clique. -/
def HasK5 (E : Finset (Finset V)) : Prop := ∃ Q : Finset V, Q.card = 5 ∧ OClique E Q

end BK9.Hyper

end

/-! ## Hyper.FourColourStep -/

section
/-!
# The four-colour step: from `K₅` minus an edge to `K₅` or `O₅` (v3 note A-019)

Let `l₁ l₂ l₃` be pairwise adjacent lows, each adjacent to the two removable degree-five vertices
`p ≠ q` (`K5Minus`).  Then

* `Cfg.no_pq`: no edge contains both `p` and `q`;
* `ident E {l₁, l₂, l₃} p q`: delete the lows and identify `q` with `p`.  The result is again a
  context (`Cfg.ctx'`) with fewer vertices (`Cfg.card_verts'`) in which `p` is removable of
  degree at most four (`Cfg.rem_p'`, `Cfg.hdeg_p'`);
* `four_colour_step`: a five-clique or an `O₅` component of the identified family gives one of `E`.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

/-! ### Pairs at a vertex -/

theorem pair_right_inj {u a b : V} (h : ({u, a} : Finset V) = {u, b}) (ha : a ≠ u) : a = b := by
  have hm : a ∈ ({u, b} : Finset V) := by
    rw [← h]
    simp
  rcases mem_insert.mp hm with h' | h'
  · exact absurd h' ha
  · exact mem_singleton.mp h'

theorem ne_of_pair_mem (hwf : WF E) {a b : V} (h : ({a, b} : Finset V) ∈ E) : a ≠ b := by
  rintro rfl
  have := hwf _ h
  simp at this

theorem card_image_pair {v : V} {T : Finset V} (hv : v ∉ T) :
    (T.image fun w => ({v, w} : Finset V)).card = T.card := by
  apply card_image_of_injOn
  intro a ha b _ hab
  exact pair_right_inj hab (fun h : a = v => hv (h ▸ ha))

theorem image_pair_subset {v : V} {T : Finset V} (hT : ∀ w ∈ T, ({v, w} : Finset V) ∈ E) :
    (T.image fun w => ({v, w} : Finset V)) ⊆ E.filter fun e => v ∈ e := by
  intro e he
  obtain ⟨w, hw, rfl⟩ := mem_image.mp he
  exact mem_filter.mpr ⟨hT w hw, by simp⟩

/-- A vertex joined to every member of `T` has degree at least `|T|`. -/
theorem card_le_hdeg {v : V} {T : Finset V} (hv : v ∉ T)
    (hT : ∀ w ∈ T, ({v, w} : Finset V) ∈ E) : T.card ≤ hdeg E v := by
  rw [← card_image_pair hv]
  exact card_le_card (image_pair_subset hT)

/-- If `v` is joined to every member of `T` and has degree at most `|T|`, every edge through `v`
is one of those pairs. -/
theorem edges_at {v : V} {T : Finset V} (hv : v ∉ T) (hT : ∀ w ∈ T, ({v, w} : Finset V) ∈ E)
    (hd : hdeg E v ≤ T.card) {e : Finset V} (he : e ∈ E) (hve : v ∈ e) :
    ∃ w ∈ T, e = {v, w} := by
  have heq := eq_of_subset_of_card_le (image_pair_subset hT)
    (by rw [card_image_pair hv]; exact hd)
  have hm : e ∈ T.image fun w => ({v, w} : Finset V) := by
    rw [heq]
    exact mem_filter.mpr ⟨he, hve⟩
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hm
  exact ⟨w, hw, rfl⟩

/-- The edges through `v` avoiding `L`, plus the pairs from `v` to `L`, are edges through `v`. -/
theorem card_avoid_add_le {v : V} {L : Finset V} (hv : v ∉ L)
    (hL : ∀ l ∈ L, ({v, l} : Finset V) ∈ E) :
    (E.filter fun e => v ∈ e ∧ Disjoint e L).card + L.card ≤ hdeg E v := by
  rw [← card_image_pair hv, ← card_union_of_disjoint]
  · apply card_le_card
    intro e he
    rcases mem_union.mp he with h | h
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
    · exact image_pair_subset hL h
  · rw [disjoint_left]
    intro e h1 h2
    obtain ⟨l, hl, rfl⟩ := mem_image.mp h2
    exact disjoint_left.mp (mem_filter.mp h1).2.2 (by simp) hl

theorem card_four {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset V).card = 4 := by
  rw [card_insert_of_notMem (by simp [hab, hac, had]),
    card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]

/-! ### The configuration -/

/-- The nine edges of `K₅` minus the edge `pq`. -/
def nine (l₁ l₂ l₃ p q : V) : Finset (Finset V) :=
  {{l₁, l₂}, {l₁, l₃}, {l₂, l₃}, {p, l₁}, {p, l₂}, {p, l₃}, {q, l₁}, {q, l₂}, {q, l₃}}

/-- Working form of `Ctx E` together with `K5Minus E l₁ l₂ l₃ p q`. -/
structure Cfg (E : Finset (Finset V)) (l₁ l₂ l₃ p q : V) : Prop where
  ctx : Ctx E
  h12 : l₁ ≠ l₂
  h13 : l₁ ≠ l₃
  h23 : l₂ ≠ l₃
  h1p : l₁ ≠ p
  h2p : l₂ ≠ p
  h3p : l₃ ≠ p
  h1q : l₁ ≠ q
  h2q : l₂ ≠ q
  h3q : l₃ ≠ q
  hpq : p ≠ q
  rem1 : Rem E 4 l₁
  remp : Rem E 4 p
  degp : hdeg E p = 5
  remq : Rem E 4 q
  degq : hdeg E q = 5
  sub : nine l₁ l₂ l₃ p q ⊆ E
  low : ∀ e ∈ E, ¬ Disjoint e ({l₁, l₂, l₃} : Finset V) → e ∈ nine l₁ l₂ l₃ p q

theorem Cfg.of_K5Minus (hC : Ctx E) {l₁ l₂ l₃ p q : V} (hK : K5Minus E l₁ l₂ l₃ p q) :
    Cfg E l₁ l₂ l₃ p q := by
  obtain ⟨hl1, hl2, hl3, hrp, hdp, hrq, hdq, hpq, e12, e13, e23, e1p, e2p, e3p, e1q, e2q, e3q⟩ := hK
  have h12 := ne_of_pair_mem hC.wf e12
  have h13 := ne_of_pair_mem hC.wf e13
  have h23 := ne_of_pair_mem hC.wf e23
  have h1p := ne_of_pair_mem hC.wf e1p
  have h2p := ne_of_pair_mem hC.wf e2p
  have h3p := ne_of_pair_mem hC.wf e3p
  have h1q := ne_of_pair_mem hC.wf e1q
  have h2q := ne_of_pair_mem hC.wf e2q
  have h3q := ne_of_pair_mem hC.wf e3q
  have e21 : ({l₂, l₁} : Finset V) ∈ E := by rw [pair_comm]; exact e12
  have e31 : ({l₃, l₁} : Finset V) ∈ E := by rw [pair_comm]; exact e13
  have e32 : ({l₃, l₂} : Finset V) ∈ E := by rw [pair_comm]; exact e23
  refine ⟨hC, h12, h13, h23, h1p, h2p, h3p, h1q, h2q, h3q, hpq, hl1.1, hrp, hdp, hrq, hdq, ?_, ?_⟩
  · intro e he
    simp only [nine, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e12
    · exact e13
    · exact e23
    · rw [pair_comm]; exact e1p
    · rw [pair_comm]; exact e2p
    · rw [pair_comm]; exact e3p
    · rw [pair_comm]; exact e1q
    · rw [pair_comm]; exact e2q
    · rw [pair_comm]; exact e3q
  · intro e he hnd
    obtain ⟨l, hle, hlL⟩ := not_disjoint_iff.mp hnd
    simp only [mem_insert, mem_singleton] at hlL
    simp only [nine, mem_insert, mem_singleton]
    rcases hlL with rfl | rfl | rfl
    · have hT : ∀ w ∈ ({l₂, l₃, p, q} : Finset V), ({l, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {l₂, l₃, p, q}) (by simp [h12, h13, h1p, h1q]) hT
        (by rw [hl1.2, card_four h23 h2p h2q h3p h3q hpq]) he hle
      simp only [mem_insert, mem_singleton] at hw
      have c1 := pair_comm l p
      have c2 := pair_comm l q
      rcases hw with rfl | rfl | rfl | rfl <;> tauto
    · have hT : ∀ w ∈ ({l₁, l₃, p, q} : Finset V), ({l, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {l₁, l₃, p, q}) (by simp [h12.symm, h23, h2p, h2q]) hT
        (by rw [hl2.2, card_four h13 h1p h1q h3p h3q hpq]) he hle
      simp only [mem_insert, mem_singleton] at hw
      have c0 := pair_comm l l₁
      have c1 := pair_comm l p
      have c2 := pair_comm l q
      rcases hw with rfl | rfl | rfl | rfl <;> tauto
    · have hT : ∀ w ∈ ({l₁, l₂, p, q} : Finset V), ({l, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {l₁, l₂, p, q})
        (by simp [h13.symm, h23.symm, h3p, h3q]) hT
        (by rw [hl3.2, card_four h12 h1p h1q h2p h2q hpq]) he hle
      simp only [mem_insert, mem_singleton] at hw
      have c0 := pair_comm l l₁
      have c0' := pair_comm l l₂
      have c1 := pair_comm l p
      have c2 := pair_comm l q
      rcases hw with rfl | rfl | rfl | rfl <;> tauto

section Config

variable {l₁ l₂ l₃ p q : V}

theorem Cfg.p_notMem (h : Cfg E l₁ l₂ l₃ p q) : p ∉ ({l₁, l₂, l₃} : Finset V) := by
  simp [h.h1p.symm, h.h2p.symm, h.h3p.symm]

theorem Cfg.q_notMem (h : Cfg E l₁ l₂ l₃ p q) : q ∉ ({l₁, l₂, l₃} : Finset V) := by
  simp [h.h1q.symm, h.h2q.symm, h.h3q.symm]

theorem Cfg.card_lows (h : Cfg E l₁ l₂ l₃ p q) : ({l₁, l₂, l₃} : Finset V).card = 3 :=
  card_eq_three.mpr ⟨l₁, l₂, l₃, h.h12, h.h13, h.h23, rfl⟩

theorem Cfg.edge_p (h : Cfg E l₁ l₂ l₃ p q) :
    ∀ l ∈ ({l₁, l₂, l₃} : Finset V), ({p, l} : Finset V) ∈ E := by
  intro l hl
  apply h.sub
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> simp [nine]

theorem Cfg.edge_q (h : Cfg E l₁ l₂ l₃ p q) :
    ∀ l ∈ ({l₁, l₂, l₃} : Finset V), ({q, l} : Finset V) ∈ E := by
  intro l hl
  apply h.sub
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> simp [nine]

/-- A member of one of the nine edges is one of the five vertices. -/
theorem mem_of_mem_nine {e : Finset V} {u : V} (he : e ∈ nine l₁ l₂ l₃ p q) (hu : u ∈ e) :
    u ∈ ({l₁, l₂, l₃} : Finset V) ∨ u = p ∨ u = q := by
  simp only [nine, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [mem_insert, mem_singleton] at hu ⊢; tauto)

/-- None of the nine edges contains both `p` and `q`. -/
theorem Cfg.not_pq_nine (h : Cfg E l₁ l₂ l₃ p q) {e : Finset V} (he : e ∈ nine l₁ l₂ l₃ p q)
    (hp : p ∈ e) (hq : q ∈ e) : False := by
  have := h.h1p
  have := h.h2p
  have := h.h3p
  have := h.h1q
  have := h.h2q
  have := h.h3q
  have := h.hpq
  simp only [nine, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [mem_insert, mem_singleton] at hp hq; grind)

theorem Cfg.pq_notMem (h : Cfg E l₁ l₂ l₃ p q) : ({p, q} : Finset V) ∉ E := fun hm =>
  h.ctx.ind p q h.remp h.remq h.degp h.degq ⟨h.hpq, hm⟩

theorem Cfg.card_Rp (h : Cfg E l₁ l₂ l₃ p q) :
    (E.filter fun e => p ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V)).card ≤ 2 := by
  have h1 := card_avoid_add_le h.p_notMem h.edge_p
  rw [h.card_lows, h.degp] at h1
  omega

theorem Cfg.card_Rq (h : Cfg E l₁ l₂ l₃ p q) :
    (E.filter fun e => q ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V)).card ≤ 2 := by
  have h1 := card_avoid_add_le h.q_notMem h.edge_q
  rw [h.card_lows, h.degq] at h1
  omega

/-! ### The recolouring -/

/-- Colour `p` and `q` with `α`, the lows with the three other colours, the rest by `c`. -/
def rc (l₁ l₂ l₃ p q : V) (c : V → ℕ) (α : ℕ) (v : V) : ℕ :=
  if v = l₁ then (α + 1) % 4 else if v = l₂ then (α + 2) % 4 else if v = l₃ then (α + 3) % 4
  else if v = p ∨ v = q then α else c v

theorem rc_lt {c : V → ℕ} {α : ℕ} (hc : ∀ v, c v < 4) (hα : α < 4) (v : V) :
    rc l₁ l₂ l₃ p q c α v < 4 := by
  have := hc v
  unfold rc
  split_ifs <;> omega

theorem rc_l1 (c : V → ℕ) (α : ℕ) : rc l₁ l₂ l₃ p q c α l₁ = (α + 1) % 4 := by
  simp [rc]

theorem Cfg.rc_l2 (h : Cfg E l₁ l₂ l₃ p q) (c : V → ℕ) (α : ℕ) :
    rc l₁ l₂ l₃ p q c α l₂ = (α + 2) % 4 := by
  simp [rc, h.h12.symm]

theorem Cfg.rc_l3 (h : Cfg E l₁ l₂ l₃ p q) (c : V → ℕ) (α : ℕ) :
    rc l₁ l₂ l₃ p q c α l₃ = (α + 3) % 4 := by
  simp [rc, h.h13.symm, h.h23.symm]

theorem Cfg.rc_p (h : Cfg E l₁ l₂ l₃ p q) (c : V → ℕ) (α : ℕ) :
    rc l₁ l₂ l₃ p q c α p = α := by
  simp [rc, h.h1p.symm, h.h2p.symm, h.h3p.symm]

theorem Cfg.rc_q (h : Cfg E l₁ l₂ l₃ p q) (c : V → ℕ) (α : ℕ) :
    rc l₁ l₂ l₃ p q c α q = α := by
  simp [rc, h.h1q.symm, h.h2q.symm, h.h3q.symm]

theorem rc_of_notMem {c : V → ℕ} {α : ℕ} {v : V} (hL : v ∉ ({l₁, l₂, l₃} : Finset V))
    (hp : v ≠ p) (hq : v ≠ q) : rc l₁ l₂ l₃ p q c α v = c v := by
  simp only [mem_insert, mem_singleton, not_or] at hL
  simp [rc, hL, hp, hq]

/-- With `α` the colour of `p`, only `q` and the lows change colour. -/
theorem Cfg.rc_self (h : Cfg E l₁ l₂ l₃ p q) (c : V → ℕ) {v : V}
    (hL : v ∉ ({l₁, l₂, l₃} : Finset V)) (hq : v ≠ q) : rc l₁ l₂ l₃ p q c (c p) v = c v := by
  by_cases hp : v = p
  · subst hp
    exact h.rc_p c _
  · exact rc_of_notMem hL hp hq

/-- The recolouring is proper on the nine edges. -/
theorem Cfg.rc_nine (h : Cfg E l₁ l₂ l₃ p q) (c : V → ℕ) {α : ℕ} (hα : α < 4) {e : Finset V}
    (he : e ∈ nine l₁ l₂ l₃ p q) :
    ∃ a ∈ e, ∃ b ∈ e, rc l₁ l₂ l₃ p q c α a ≠ rc l₁ l₂ l₃ p q c α b := by
  have hα' : α < 4 := hα
  simp only [nine, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨l₁, by simp, l₂, by simp, by rw [rc_l1, h.rc_l2]; omega⟩
  · exact ⟨l₁, by simp, l₃, by simp, by rw [rc_l1, h.rc_l3]; omega⟩
  · exact ⟨l₂, by simp, l₃, by simp, by rw [h.rc_l2, h.rc_l3]; omega⟩
  · exact ⟨p, by simp, l₁, by simp, by rw [rc_l1, h.rc_p]; omega⟩
  · exact ⟨p, by simp, l₂, by simp, by rw [h.rc_l2, h.rc_p]; omega⟩
  · exact ⟨p, by simp, l₃, by simp, by rw [h.rc_l3, h.rc_p]; omega⟩
  · exact ⟨q, by simp, l₁, by simp, by rw [rc_l1, h.rc_q]; omega⟩
  · exact ⟨q, by simp, l₂, by simp, by rw [h.rc_l2, h.rc_q]; omega⟩
  · exact ⟨q, by simp, l₃, by simp, by rw [h.rc_l3, h.rc_q]; omega⟩

/-- **(a)** No edge contains both `p` and `q`: otherwise only three edges through `p` or `q`
avoid the lows, a colour `α` is free for `p` and `q` together, and `E` is 4-colourable. -/
theorem Cfg.no_pq (h : Cfg E l₁ l₂ l₃ p q) {g₀ : Finset V} (hg₀ : g₀ ∈ E) (hp : p ∈ g₀)
    (hq : q ∈ g₀) : False := by
  have hdis : Disjoint g₀ ({l₁, l₂, l₃} : Finset V) := by
    by_contra hnd
    exact h.not_pq_nine (h.low g₀ hg₀ hnd) hp hq
  have hcard : ((E.filter fun e => p ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V)) ∪
      (E.filter fun e => q ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))).card ≤ 3 := by
    have h1 := card_union_add_card_inter
      (E.filter fun e => p ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))
      (E.filter fun e => q ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))
    have h2 : 0 < ((E.filter fun e => p ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V)) ∩
        (E.filter fun e => q ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))).card :=
      card_pos.mpr ⟨g₀, mem_inter.mpr
        ⟨mem_filter.mpr ⟨hg₀, hp, hdis⟩, mem_filter.mpr ⟨hg₀, hq, hdis⟩⟩⟩
    have := h.card_Rp
    have := h.card_Rq
    omega
  have hmemR : ∀ g, g ∈ ((E.filter fun e => p ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V)) ∪
      (E.filter fun e => q ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))) ↔
      g ∈ E ∧ (p ∈ g ∨ q ∈ g) ∧ Disjoint g ({l₁, l₂, l₃} : Finset V) := by
    intro g
    simp only [mem_union, mem_filter]
    tauto
  generalize ((E.filter fun e => p ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V)) ∪
      (E.filter fun e => q ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))) = R at hcard hmemR
  have hwit : ∀ g ∈ R, ∃ w, w ∈ g ∧ w ≠ p ∧ w ≠ q := by
    intro g hg
    have hgE : g ∈ E := ((hmemR g).mp hg).1
    by_contra hno
    push Not at hno
    have hsub : g ⊆ {p, q} := by
      intro w hw
      by_cases hwp : w = p
      · simp [hwp]
      · simp [hno w hw hwp]
    have heq : g = {p, q} :=
      eq_of_subset_of_card_le hsub (by rw [card_pair h.hpq]; exact h.ctx.wf g hgE)
    exact h.pq_notMem (heq ▸ hgE)
  have : Nonempty V := ⟨p⟩
  choose! f hf using hwit
  obtain ⟨c, hc1, hc2⟩ := h.rem1
  have hlt : (R.image fun g => c (f g)).card < (range 4).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le (by omega)
  obtain ⟨α, hα, hnα⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [mem_range] at hα
  refine h.ctx.ncol ⟨rc l₁ l₂ l₃ p q c α, rc_lt hc1 hα, fun e he => ?_⟩
  by_cases hd : Disjoint e ({l₁, l₂, l₃} : Finset V)
  · by_cases hpq : p ∈ e ∨ q ∈ e
    · have heR : e ∈ R := (hmemR e).mpr ⟨he, hpq, hd⟩
      obtain ⟨hfe, hfp, hfq⟩ := hf e heR
      have hrc : rc l₁ l₂ l₃ p q c α (f e) = c (f e) :=
        rc_of_notMem (disjoint_left.mp hd hfe) hfp hfq
      have hne : c (f e) ≠ α := fun heq => hnα (mem_image.mpr ⟨e, heR, heq⟩)
      rcases hpq with hp' | hq'
      · exact ⟨f e, hfe, p, hp', by rw [hrc, h.rc_p]; exact hne⟩
      · exact ⟨f e, hfe, q, hq', by rw [hrc, h.rc_q]; exact hne⟩
    · push Not at hpq
      have hl1 : l₁ ∉ e := fun hl => disjoint_left.mp hd hl (by simp)
      obtain ⟨a, ha, b, hb, hab⟩ := hc2 e (mem_del.mpr ⟨he, hl1⟩)
      refine ⟨a, ha, b, hb, ?_⟩
      rw [rc_of_notMem (disjoint_left.mp hd ha) (fun hh : a = p => hpq.1 (hh ▸ ha))
          (fun hh : a = q => hpq.2 (hh ▸ ha)),
        rc_of_notMem (disjoint_left.mp hd hb) (fun hh : b = p => hpq.1 (hh ▸ hb))
          (fun hh : b = q => hpq.2 (hh ▸ hb))]
      exact hab
  · exact h.rc_nine c hα (h.low e he hd)

end Config

/-! ### Identifying `q` with `p` -/

/-- Replace `q` by `p` in an edge. -/
def sig (p q : V) (e : Finset V) : Finset V := if q ∈ e then insert p (e.erase q) else e

/-- Delete the vertices of `L` (with their edges) and identify `q` with `p`. -/
def ident (E : Finset (Finset V)) (L : Finset V) (p q : V) : Finset (Finset V) :=
  (E.filter fun e => Disjoint e L).image (sig p q)

section Sig

variable {L : Finset V} {p q : V} {e : Finset V}

theorem sig_of_mem (h : q ∈ e) : sig p q e = insert p (e.erase q) := by
  simp [sig, h]

theorem sig_of_notMem (h : q ∉ e) : sig p q e = e := by
  simp [sig, h]

theorem mem_sig_of_ne {w : V} (hp : w ≠ p) (hq : w ≠ q) : w ∈ sig p q e ↔ w ∈ e := by
  unfold sig
  split_ifs <;> simp [hp, hq]

theorem q_notMem_sig (hpq : p ≠ q) : q ∉ sig p q e := by
  unfold sig
  split_ifs with h
  · simp [hpq.symm]
  · exact h

theorem p_mem_sig : p ∈ sig p q e ↔ p ∈ e ∨ q ∈ e := by
  unfold sig
  split_ifs with h
  · simp [h]
  · simp [h]

theorem sig_subset : sig p q e ⊆ insert p e := by
  unfold sig
  split_ifs with h
  · exact insert_subset_insert _ (erase_subset _ _)
  · exact subset_insert _ _

theorem sig_of_p_notMem (h : p ∉ sig p q e) : sig p q e = e :=
  sig_of_notMem fun hq => h (p_mem_sig.mpr (Or.inr hq))

theorem card_sig (h : ¬ (p ∈ e ∧ q ∈ e)) : (sig p q e).card = e.card := by
  by_cases hq : q ∈ e
  · have hp : p ∉ e.erase q := fun hp => h ⟨(mem_erase.mp hp).2, hq⟩
    rw [sig_of_mem hq, card_insert_of_notMem hp, card_erase_add_one hq]
  · rw [sig_of_notMem hq]

theorem mem_ident {e' : Finset V} :
    e' ∈ ident E L p q ↔ ∃ e ∈ E, Disjoint e L ∧ sig p q e = e' := by
  simp [ident, and_assoc]

theorem sig_mem_ident (he : e ∈ E) (hd : Disjoint e L) : sig p q e ∈ ident E L p q :=
  mem_ident.mpr ⟨e, he, hd, rfl⟩

/-- An edge of the identified family that avoids `p` is an edge of `E`. -/
theorem mem_of_mem_ident {e' : Finset V} (he' : e' ∈ ident E L p q) (hp : p ∉ e') :
    e' ∈ E ∧ Disjoint e' L ∧ q ∉ e' := by
  obtain ⟨e, he, hd, rfl⟩ := mem_ident.mp he'
  have hq : q ∉ e := fun hq => hp (p_mem_sig.mpr (Or.inr hq))
  rw [sig_of_notMem hq]
  exact ⟨he, hd, hq⟩

/-- The vertices of the identified family avoid `L` and `q`. -/
theorem notMem_of_mem_ident (hpL : p ∉ L) (hpq : p ≠ q) {e' : Finset V}
    (he' : e' ∈ ident E L p q) {w : V} (hw : w ∈ e') : w ∉ L ∧ w ≠ q := by
  obtain ⟨e, he, hd, rfl⟩ := mem_ident.mp he'
  refine ⟨fun hL => ?_, fun hq => q_notMem_sig hpq (hq ▸ hw)⟩
  rcases mem_insert.mp (sig_subset hw) with rfl | hwe
  · exact hpL hL
  · exact disjoint_left.mp hd hwe hL

/-- Away from `p` and `q` degrees do not go up. -/
theorem hdeg_ident_le {w : V} (hp : w ≠ p) (hq : w ≠ q) :
    hdeg (ident E L p q) w ≤ hdeg E w := by
  have hsub : ((ident E L p q).filter fun e => w ∈ e) ⊆
      (E.filter fun e => w ∈ e).image (sig p q) := by
    intro e' he'
    obtain ⟨hm, hw⟩ := mem_filter.mp he'
    obtain ⟨e, he, -, rfl⟩ := mem_ident.mp hm
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, (mem_sig_of_ne hp hq).mp hw⟩, rfl⟩
  exact le_trans (card_le_card hsub) card_image_le

/-- If `sig p q e` is the pair `{p, w}` and `e` contains `q` but not `p`, then `e = {q, w}`. -/
theorem eq_pair_of_sig {w : V} (hq : q ∈ e) (hp : p ∉ e) (hwp : w ≠ p)
    (h : sig p q e = {p, w}) : e = {q, w} := by
  rw [sig_of_mem hq] at h
  ext x
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hx
    by_cases hxq : x = q
    · exact Or.inl hxq
    · have hm : x ∈ ({p, w} : Finset V) := by
        rw [← h]
        exact mem_insert_of_mem (mem_erase.mpr ⟨hxq, hx⟩)
      rcases mem_insert.mp hm with rfl | hm
      · exact absurd hx hp
      · exact Or.inr (mem_singleton.mp hm)
  · rintro (rfl | rfl)
    · exact hq
    · have hm : x ∈ insert p (e.erase q) := by
        rw [h]
        simp
      exact (mem_erase.mp ((mem_insert.mp hm).resolve_left hwp)).2

end Sig

section Ident

variable {l₁ l₂ l₃ p q : V}

/-- **(b0)** -/
theorem Cfg.wf' (h : Cfg E l₁ l₂ l₃ p q) : WF (ident E {l₁, l₂, l₃} p q) := by
  intro e' he'
  obtain ⟨e, he, -, rfl⟩ := mem_ident.mp he'
  rw [card_sig fun hpq => h.no_pq he hpq.1 hpq.2]
  exact h.ctx.wf e he

/-- A member of `sig p q e` comes from a member of `e` with the same colour. -/
theorem Cfg.rc_back (h : Cfg E l₁ l₂ l₃ p q) (c : V → ℕ) {e : Finset V}
    (hd : Disjoint e ({l₁, l₂, l₃} : Finset V)) {a : V} (ha : a ∈ sig p q e) :
    ∃ a' ∈ e, rc l₁ l₂ l₃ p q c (c p) a' = c a := by
  by_cases hq : q ∈ e
  · rw [sig_of_mem hq] at ha
    rcases mem_insert.mp ha with rfl | ha'
    · exact ⟨q, hq, h.rc_q c _⟩
    · exact ⟨a, (mem_erase.mp ha').2,
        h.rc_self c (disjoint_left.mp hd (mem_erase.mp ha').2) (mem_erase.mp ha').1⟩
  · rw [sig_of_notMem hq] at ha
    exact ⟨a, ha, h.rc_self c (disjoint_left.mp hd ha) (fun hh : a = q => hq (hh ▸ ha))⟩

/-- **(b1)** A colouring of the identified family lifts to `E`. -/
theorem Cfg.rc_edge (h : Cfg E l₁ l₂ l₃ p q) {c : V → ℕ} (hc : ∀ v, c v < 4) {e : Finset V}
    (he : e ∈ E)
    (hgood : Disjoint e ({l₁, l₂, l₃} : Finset V) → ∃ a ∈ sig p q e, ∃ b ∈ sig p q e, c a ≠ c b) :
    ∃ a ∈ e, ∃ b ∈ e, rc l₁ l₂ l₃ p q c (c p) a ≠ rc l₁ l₂ l₃ p q c (c p) b := by
  by_cases hd : Disjoint e ({l₁, l₂, l₃} : Finset V)
  · obtain ⟨a, ha, b, hb, hab⟩ := hgood hd
    obtain ⟨a', ha', hca⟩ := h.rc_back c hd ha
    obtain ⟨b', hb', hcb⟩ := h.rc_back c hd hb
    exact ⟨a', ha', b', hb', by rw [hca, hcb]; exact hab⟩
  · exact h.rc_nine c (hc p) (h.low e he hd)

theorem Cfg.ncol' (h : Cfg E l₁ l₂ l₃ p q) : ¬ HCol (ident E {l₁, l₂, l₃} p q) 4 := by
  rintro ⟨c, hc1, hc2⟩
  exact h.ctx.ncol ⟨rc l₁ l₂ l₃ p q c (c p), rc_lt hc1 (hc1 p), fun e he =>
    h.rc_edge hc1 he fun hd => hc2 _ (sig_mem_ident he hd)⟩

theorem Cfg.rem_lift (h : Cfg E l₁ l₂ l₃ p q) {w : V} (hr : Rem (ident E {l₁, l₂, l₃} p q) 4 w)
    (hwp : w ≠ p) : Rem E 4 w ∧ w ∉ ({l₁, l₂, l₃} : Finset V) ∧ w ≠ q := by
  have hpos : 0 < hdeg (ident E {l₁, l₂, l₃} p q) w :=
    lt_of_lt_of_le (by norm_num) (le_hdeg_of_rem h.wf' h.ncol' hr)
  obtain ⟨e', he', hwe'⟩ := mem_verts.mp (hdeg_pos_iff.mp hpos)
  obtain ⟨hwL, hwq⟩ := notMem_of_mem_ident h.p_notMem h.hpq he' hwe'
  refine ⟨?_, hwL, hwq⟩
  obtain ⟨c, hc1, hc2⟩ := hr
  refine ⟨rc l₁ l₂ l₃ p q c (c p), rc_lt hc1 (hc1 p), fun e he => ?_⟩
  obtain ⟨heE, hwe⟩ := mem_del.mp he
  exact h.rc_edge hc1 heE fun hd => hc2 _ (mem_del.mpr ⟨sig_mem_ident heE hd,
    fun hw => hwe ((mem_sig_of_ne hwp hwq).mp hw)⟩)

/-- **(b2)** -/
theorem Cfg.rem_p' (h : Cfg E l₁ l₂ l₃ p q) : Rem (ident E {l₁, l₂, l₃} p q) 4 p := by
  refine HCol.mono h.rem1 fun e' he' => ?_
  obtain ⟨hm, hp⟩ := mem_del.mp he'
  obtain ⟨heE, hd, -⟩ := mem_of_mem_ident hm hp
  exact mem_del.mpr ⟨heE, fun hl => disjoint_left.mp hd hl (by simp)⟩

/-- **(b3)** -/
theorem Cfg.hdeg_p' (h : Cfg E l₁ l₂ l₃ p q) : hdeg (ident E {l₁, l₂, l₃} p q) p ≤ 4 := by
  have hsub : ((ident E {l₁, l₂, l₃} p q).filter fun e => p ∈ e) ⊆
      ((E.filter fun e => p ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V)) ∪
        (E.filter fun e => q ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))).image (sig p q) := by
    intro e' he'
    obtain ⟨hm, hp⟩ := mem_filter.mp he'
    obtain ⟨e, he, hd, rfl⟩ := mem_ident.mp hm
    refine mem_image.mpr ⟨e, ?_, rfl⟩
    rcases p_mem_sig.mp hp with hp' | hq'
    · exact mem_union_left _ (mem_filter.mpr ⟨he, hp', hd⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he, hq', hd⟩)
  have h1 := card_le_card hsub
  have h2 := card_image_le (s := (E.filter fun e => p ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V)) ∪
        (E.filter fun e => q ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))) (f := sig p q)
  have h3 := card_union_le (E.filter fun e => p ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))
        (E.filter fun e => q ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))
  have := h.card_Rp
  have := h.card_Rq
  unfold hdeg
  omega

/-- **(b5)** The identified family is again a context. -/
theorem Cfg.ctx' (h : Cfg E l₁ l₂ l₃ p q) : Ctx (ident E {l₁, l₂, l₃} p q) where
  wf := h.wf'
  ncol := h.ncol'
  deg5 := by
    intro v hv
    by_cases hvp : v = p
    · have := h.hdeg_p'
      rw [hvp]
      omega
    · obtain ⟨hr, -, hvq⟩ := h.rem_lift hv hvp
      exact le_trans (hdeg_ident_le hvp hvq) (h.ctx.deg5 v hr)
  ind := by
    intro u v hu hv hdu hdv hadj
    have hp4 := h.hdeg_p'
    have hup : u ≠ p := fun hh => by rw [hh] at hdu; omega
    have hvp : v ≠ p := fun hh => by rw [hh] at hdv; omega
    obtain ⟨hru, -, huq⟩ := h.rem_lift hu hup
    obtain ⟨hrv, -, hvq⟩ := h.rem_lift hv hvp
    have h1 := hdeg_ident_le (E := E) (L := {l₁, l₂, l₃}) hup huq
    have h2 := hdeg_ident_le (E := E) (L := {l₁, l₂, l₃}) hvp hvq
    have h3 := h.ctx.deg5 u hru
    have h4 := h.ctx.deg5 v hrv
    have hpuv : p ∉ ({u, v} : Finset V) := by
      simp [hup.symm, hvp.symm]
    exact h.ctx.ind u v hru hrv (by omega) (by omega) ⟨hadj.1, (mem_of_mem_ident hadj.2 hpuv).1⟩

/-- **(b6)** -/
theorem Cfg.card_verts' (h : Cfg E l₁ l₂ l₃ p q) :
    (verts (ident E {l₁, l₂, l₃} p q)).card < (verts E).card := by
  have hl1 : l₁ ∈ verts E := mem_verts.mpr ⟨{p, l₁}, h.edge_p l₁ (by simp), by simp⟩
  have hpv : p ∈ verts E := mem_verts.mpr ⟨{p, l₁}, h.edge_p l₁ (by simp), by simp⟩
  have hsub : verts (ident E {l₁, l₂, l₃} p q) ⊆ (verts E).erase l₁ := by
    intro v hv
    obtain ⟨e', he', hve'⟩ := mem_verts.mp hv
    have hvL := (notMem_of_mem_ident h.p_notMem h.hpq he' hve').1
    have hv1 : v ≠ l₁ := fun hh => hvL (by simp [hh])
    obtain ⟨e, he, -, rfl⟩ := mem_ident.mp he'
    refine mem_erase.mpr ⟨hv1, ?_⟩
    rcases mem_insert.mp (sig_subset hve') with rfl | hve
    · exact hpv
    · exact mem_verts.mpr ⟨e, he, hve⟩
  exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem hl1)

/-- **(b7)** An ordinary neighbour of `p` in the identified family is low in `E`, lies outside
the five vertices, and is a neighbour of `p` or of `q` in `E`. -/
theorem Cfg.nbr_p (h : Cfg E l₁ l₂ l₃ p q) {w : V}
    (hpw : ({p, w} : Finset V) ∈ ident E {l₁, l₂, l₃} p q) (hwp : w ≠ p) :
    Rem E 4 w ∧ hdeg E w = 4 ∧ w ∉ ({l₁, l₂, l₃} : Finset V) ∧ w ≠ q ∧
      (({p, w} : Finset V) ∈ E ∨ ({q, w} : Finset V) ∈ E) := by
  have hr' : Rem (ident E {l₁, l₂, l₃} p q) 4 w :=
    rem_of_edge h.wf' h.ncol' h.rem_p' h.hdeg_p' hpw (by simp) (by simp) hwp
  obtain ⟨hr, hwL, hwq⟩ := h.rem_lift hr' hwp
  have h4 := h.ctx.four_le hr
  have h5 := h.ctx.deg5 w hr
  obtain ⟨e, he, hd, hse⟩ := mem_ident.mp hpw
  by_cases hq : q ∈ e
  · have hpe : p ∉ e := fun hp => h.no_pq he hp hq
    have heq := eq_pair_of_sig hq hpe hwp hse
    rw [heq] at he
    have hne : hdeg E w ≠ 5 := fun hd5 =>
      h.ctx.ind q w h.remq hr h.degq hd5 ⟨hwq.symm, he⟩
    exact ⟨hr, by omega, hwL, hwq, Or.inr he⟩
  · rw [sig_of_notMem hq] at hse
    rw [hse] at he
    have hne : hdeg E w ≠ 5 := fun hd5 =>
      h.ctx.ind p w h.remp hr h.degp hd5 ⟨hwp.symm, he⟩
    exact ⟨hr, by omega, hwL, hwq, Or.inl he⟩

end Ident

/-! ### `O₅` components -/

section O5

variable {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}

theorem o5Edges_subset_verts {e : Finset V} (he : e ∈ o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    e ⊆ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ := by
  intro u hu
  simp only [o5Edges, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [o5Verts, mem_insert, mem_singleton] at hu ⊢; tauto)

theorem exists_o5Edge {u : V} (hu : u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    ∃ e ∈ o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, u ∈ e := by
  simp only [o5Verts, mem_insert, mem_singleton] at hu
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu
  · exact ⟨{t₁, t₂}, by simp [o5Edges], by simp [hu]⟩
  · exact ⟨{t₁, t₂}, by simp [o5Edges], by simp [hu]⟩
  · exact ⟨{t₁, t₃}, by simp [o5Edges], by simp [hu]⟩
  · exact ⟨{x, t₁}, by simp [o5Edges], by simp [hu]⟩
  · exact ⟨{y, t₁}, by simp [o5Edges], by simp [hu]⟩
  · exact ⟨{f₁, f₂}, by simp [o5Edges], by simp [hu]⟩
  · exact ⟨{f₁, f₂}, by simp [o5Edges], by simp [hu]⟩
  · exact ⟨{g₁, g₂}, by simp [o5Edges], by simp [hu]⟩
  · exact ⟨{g₁, g₂}, by simp [o5Edges], by simp [hu]⟩

theorem IsO5.five_le_x (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : 5 ≤ hdeg E x := by
  have hn := h.nodup
  simp at hn
  have hT : ∀ w ∈ ({t₁, t₂, t₃, f₁, f₂} : Finset V), ({x, w} : Finset V) ∈ E := by
    intro w hw
    apply h.sub
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [o5Edges]
  have hx : x ∉ ({t₁, t₂, t₃, f₁, f₂} : Finset V) := by
    simp only [mem_insert, mem_singleton]
    grind
  have hc : ({t₁, t₂, t₃, f₁, f₂} : Finset V).card = 5 := by grind
  have := card_le_hdeg hx hT
  omega

theorem IsO5.five_le_y (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : 5 ≤ hdeg E y := by
  have hn := h.nodup
  simp at hn
  have hT : ∀ w ∈ ({t₁, t₂, t₃, g₁, g₂} : Finset V), ({y, w} : Finset V) ∈ E := by
    intro w hw
    apply h.sub
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [o5Edges]
  have hy : y ∉ ({t₁, t₂, t₃, g₁, g₂} : Finset V) := by
    simp only [mem_insert, mem_singleton]
    grind
  have hc : ({t₁, t₂, t₃, g₁, g₂} : Finset V).card = 5 := by grind
  have := card_le_hdeg hy hT
  omega

/-- Every vertex of `O₅` other than `x`, `y` is adjacent to `x` or to `y`. -/
theorem IsO5.adj_xy (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V}
    (hu : u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    u = x ∨ u = y ∨ ({x, u} : Finset V) ∈ E ∨ ({y, u} : Finset V) ∈ E := by
  simp only [o5Verts, mem_insert, mem_singleton] at hu
  rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu
  · exact Or.inr (Or.inr (Or.inl (h.sub (by simp [o5Edges, hu]))))
  · exact Or.inr (Or.inr (Or.inl (h.sub (by simp [o5Edges, hu]))))
  · exact Or.inr (Or.inr (Or.inl (h.sub (by simp [o5Edges, hu]))))
  · exact Or.inl hu
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr (Or.inl (h.sub (by simp [o5Edges, hu]))))
  · exact Or.inr (Or.inr (Or.inl (h.sub (by simp [o5Edges, hu]))))
  · exact Or.inr (Or.inr (Or.inr (h.sub (by simp [o5Edges, hu]))))
  · exact Or.inr (Or.inr (Or.inr (h.sub (by simp [o5Edges, hu]))))

/-- A vertex of degree at most four all of whose ordinary neighbours have degree at most four
is not in an `O₅` component. -/
theorem IsO5.notMem_of_hub (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {v : V} (hv : hdeg E v ≤ 4)
    (hn : ∀ w, ({v, w} : Finset V) ∈ E → w ≠ v → hdeg E w ≤ 4) :
    v ∉ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ := by
  intro hmem
  have hx := h.five_le_x
  have hy := h.five_le_y
  rcases h.adj_xy hmem with hvx | hvy | hxv | hyv
  · rw [hvx] at hv
    omega
  · rw [hvy] at hv
    omega
  · have hne : x ≠ v := fun hh => by rw [hh] at hx; omega
    have := hn x (by rw [pair_comm]; exact hxv) hne
    omega
  · have hne : y ≠ v := fun hh => by rw [hh] at hy; omega
    have := hn y (by rw [pair_comm]; exact hyv) hne
    omega

end O5

/-! ### The step -/

section Step

variable {l₁ l₂ l₃ p q : V}

theorem nine_subset_o5Edges (f₁ f₂ g₁ g₂ : V) :
    nine l₁ l₂ l₃ p q ⊆ o5Edges l₁ l₂ l₃ p q f₁ f₂ g₁ g₂ := by
  intro e he
  simp only [nine, o5Edges, mem_insert, mem_singleton] at he ⊢
  tauto

/-- A clique of the identified family that avoids `p` is a clique of `E`. -/
theorem oclique_of_ident {L Q : Finset V} (hQ : OClique (ident E L p q) Q) (hp : p ∉ Q) :
    OClique E Q := by
  intro u hu v hv huv
  have hpuv : p ∉ ({u, v} : Finset V) := by
    intro hm
    rcases mem_insert.mp hm with hh | hm
    · exact hp (hh ▸ hu)
    · exact hp (mem_singleton.mp hm ▸ hv)
  exact (mem_of_mem_ident (hQ u hu v hv huv) hpuv).1

/-- An `O₅` component of the identified family avoids `p` and is an `O₅` component of `E`. -/
theorem Cfg.o5_lift (h : Cfg E l₁ l₂ l₃ p q) {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (hO : IsO5 (ident E {l₁, l₂, l₃} p q) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ := by
  have hpN : p ∉ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ := by
    refine hO.notMem_of_hub h.hdeg_p' fun w hw hwp => ?_
    obtain ⟨-, hd4, -, hwq, -⟩ := h.nbr_p hw hwp
    have := hdeg_ident_le (E := E) (L := {l₁, l₂, l₃}) hwp hwq
    omega
  refine ⟨hO.nodup, fun e he => ?_, fun e he hmeet => ?_⟩
  · exact (mem_of_mem_ident (hO.sub he) fun hp => hpN (o5Edges_subset_verts he hp)).1
  · obtain ⟨u, hue, huN⟩ := hmeet
    have hup : u ≠ p := fun hh => hpN (hh ▸ huN)
    obtain ⟨e₀, he₀, hue₀⟩ := exists_o5Edge huN
    obtain ⟨huL, huq⟩ := notMem_of_mem_ident h.p_notMem h.hpq (hO.sub he₀) hue₀
    have hd : Disjoint e ({l₁, l₂, l₃} : Finset V) := by
      by_contra hnd
      rcases mem_of_mem_nine (h.low e he hnd) hue with h1 | h1 | h1
      · exact huL h1
      · exact hup h1
      · exact huq h1
    have hs := hO.comp _ (sig_mem_ident he hd) ⟨u, (mem_sig_of_ne hup huq).mpr hue, huN⟩
    have hps : p ∉ sig p q e := fun hp => hpN (o5Edges_subset_verts hs hp)
    rw [sig_of_p_notMem hps] at hs
    exact hs

/-- Four pairwise adjacent vertices of degree four outside the five, two joined to `p` and two
to `q`, complete an `O₅` component. -/
theorem Cfg.isO5 (h : Cfg E l₁ l₂ l₃ p q) {f₁ f₂ g₁ g₂ : V} (hf : f₁ ≠ f₂) (hg : g₁ ≠ g₂)
    (h11 : f₁ ≠ g₁) (h12 : f₁ ≠ g₂) (h21 : f₂ ≠ g₁) (h22 : f₂ ≠ g₂)
    (hout : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V),
      hdeg E f = 4 ∧ f ∉ ({l₁, l₂, l₃} : Finset V) ∧ f ≠ p ∧ f ≠ q)
    (hin : ∀ a ∈ ({f₁, f₂, g₁, g₂} : Finset V), ∀ b ∈ ({f₁, f₂, g₁, g₂} : Finset V), a ≠ b →
      ({a, b} : Finset V) ∈ E)
    (hp1 : ({p, f₁} : Finset V) ∈ E) (hp2 : ({p, f₂} : Finset V) ∈ E)
    (hq1 : ({q, g₁} : Finset V) ∈ E) (hq2 : ({q, g₂} : Finset V) ∈ E) :
    IsO5 E l₁ l₂ l₃ p q f₁ f₂ g₁ g₂ := by
  have a12 := h.h12
  have a13 := h.h13
  have a23 := h.h23
  have a1p := h.h1p
  have a2p := h.h2p
  have a3p := h.h3p
  have a1q := h.h1q
  have a2q := h.h2q
  have a3q := h.h3q
  have apq := h.hpq
  obtain ⟨d1, o1, o1p, o1q⟩ := hout f₁ (by simp)
  obtain ⟨d2, o2, o2p, o2q⟩ := hout f₂ (by simp)
  obtain ⟨d3, o3, o3p, o3q⟩ := hout g₁ (by simp)
  obtain ⟨d4, o4, o4p, o4q⟩ := hout g₂ (by simp)
  simp only [mem_insert, mem_singleton, not_or] at o1 o2 o3 o4
  have eff : ({f₁, f₂} : Finset V) ∈ E := hin f₁ (by simp) f₂ (by simp) hf
  have e11 : ({f₁, g₁} : Finset V) ∈ E := hin f₁ (by simp) g₁ (by simp) h11
  have e12 : ({f₁, g₂} : Finset V) ∈ E := hin f₁ (by simp) g₂ (by simp) h12
  have e21 : ({f₂, g₁} : Finset V) ∈ E := hin f₂ (by simp) g₁ (by simp) h21
  have e22 : ({f₂, g₂} : Finset V) ∈ E := hin f₂ (by simp) g₂ (by simp) h22
  have egg : ({g₁, g₂} : Finset V) ∈ E := hin g₁ (by simp) g₂ (by simp) hg
  refine ⟨?_, ?_, ?_⟩
  · simp
    grind
  · intro e he
    simp only [o5Edges, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact eff
    · exact e11
    · exact e12
    · exact e21
    · exact e22
    · exact egg
    · exact hp1
    · exact hp2
    · exact hq1
    · exact hq2
  · rintro e he ⟨u, hue, hu⟩
    simp only [o5Verts, mem_insert, mem_singleton] at hu
    have hlow : u ∈ ({l₁, l₂, l₃} : Finset V) → e ∈ o5Edges l₁ l₂ l₃ p q f₁ f₂ g₁ g₂ := fun hL =>
      nine_subset_o5Edges _ _ _ _ (h.low e he (not_disjoint_iff.mpr ⟨u, hue, hL⟩))
    rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu
    · exact hlow (by simp [hu])
    · exact hlow (by simp [hu])
    · exact hlow (by simp [hu])
    · rw [hu] at hue
      have hT : ∀ w ∈ ({l₁, l₂, l₃, f₁, f₂} : Finset V), ({p, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw | hw | hw | hw
        · exact h.edge_p w (by simp [hw])
        · exact h.edge_p w (by simp [hw])
        · exact h.edge_p w (by simp [hw])
        · rw [hw]; exact hp1
        · rw [hw]; exact hp2
      have hn : p ∉ ({l₁, l₂, l₃, f₁, f₂} : Finset V) := by
        simp only [mem_insert, mem_singleton]
        grind
      have hc : ({l₁, l₂, l₃, f₁, f₂} : Finset V).card = 5 := by grind
      obtain ⟨w, hw, rfl⟩ := edges_at hn hT (by rw [h.degp, hc]) he hue
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [o5Edges]
    · rw [hu] at hue
      have hT : ∀ w ∈ ({l₁, l₂, l₃, g₁, g₂} : Finset V), ({q, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw | hw | hw | hw
        · exact h.edge_q w (by simp [hw])
        · exact h.edge_q w (by simp [hw])
        · exact h.edge_q w (by simp [hw])
        · rw [hw]; exact hq1
        · rw [hw]; exact hq2
      have hn : q ∉ ({l₁, l₂, l₃, g₁, g₂} : Finset V) := by
        simp only [mem_insert, mem_singleton]
        grind
      have hc : ({l₁, l₂, l₃, g₁, g₂} : Finset V).card = 5 := by grind
      obtain ⟨w, hw, rfl⟩ := edges_at hn hT (by rw [h.degq, hc]) he hue
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [o5Edges]
    · rw [hu] at hue
      have hT : ∀ w ∈ ({f₂, g₁, g₂, p} : Finset V), ({f₁, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw | hw | hw <;> rw [hw]
        · exact eff
        · exact e11
        · exact e12
        · rw [pair_comm]; exact hp1
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {f₂, g₁, g₂, p}) (by simp [hf, h11, h12, o1p]) hT
        (by rw [d1, card_four h21 h22 o2p hg o3p o4p]) he hue
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [o5Edges, pair_comm]
    · rw [hu] at hue
      have hT : ∀ w ∈ ({f₁, g₁, g₂, p} : Finset V), ({f₂, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw | hw | hw <;> rw [hw]
        · rw [pair_comm]; exact eff
        · exact e21
        · exact e22
        · rw [pair_comm]; exact hp2
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {f₁, g₁, g₂, p}) (by simp [hf.symm, h21, h22, o2p]) hT
        (by rw [d2, card_four h11 h12 o1p hg o3p o4p]) he hue
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [o5Edges, pair_comm]
    · rw [hu] at hue
      have hT : ∀ w ∈ ({f₁, f₂, g₂, q} : Finset V), ({g₁, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw | hw | hw <;> rw [hw]
        · rw [pair_comm]; exact e11
        · rw [pair_comm]; exact e21
        · exact egg
        · rw [pair_comm]; exact hq1
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {f₁, f₂, g₂, q})
        (by simp [h11.symm, h21.symm, hg, o3q]) hT
        (by rw [d3, card_four hf h12 o1q h22 o2q o4q]) he hue
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [o5Edges, pair_comm]
    · rw [hu] at hue
      have hT : ∀ w ∈ ({f₁, f₂, g₁, q} : Finset V), ({g₂, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw | hw | hw <;> rw [hw]
        · rw [pair_comm]; exact e12
        · rw [pair_comm]; exact e22
        · rw [pair_comm]; exact egg
        · rw [pair_comm]; exact hq2
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {f₁, f₂, g₁, q})
        (by simp [h12.symm, h22.symm, hg.symm, o4q]) hT
        (by rw [d4, card_four hf h11 o1q h21 o2q o3q]) he hue
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [o5Edges, pair_comm]

/-- A five-clique of the identified family through `p` gives an `O₅` component of `E`. -/
theorem Cfg.hasO5_of_k5 (h : Cfg E l₁ l₂ l₃ p q) {Q : Finset V} (hcard : Q.card = 5)
    (hQ : OClique (ident E {l₁, l₂, l₃} p q) Q) (hpQ : p ∈ Q) : HasO5 E := by
  have hFs : (Q.erase p).card = 4 := by rw [card_erase_of_mem hpQ, hcard]
  have hnb : ∀ f ∈ Q.erase p, Rem E 4 f ∧ hdeg E f = 4 ∧ f ∉ ({l₁, l₂, l₃} : Finset V) ∧ f ≠ q ∧
      (({p, f} : Finset V) ∈ E ∨ ({q, f} : Finset V) ∈ E) := fun f hf =>
    h.nbr_p (hQ p hpQ f (mem_erase.mp hf).2 (mem_erase.mp hf).1.symm) (mem_erase.mp hf).1
  have hin : ∀ a ∈ Q.erase p, ∀ b ∈ Q.erase p, a ≠ b → ({a, b} : Finset V) ∈ E := by
    intro a ha b hb hab
    have hp : p ∉ ({a, b} : Finset V) := by
      simp [(mem_erase.mp ha).1.symm, (mem_erase.mp hb).1.symm]
    exact (mem_of_mem_ident (hQ a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hab) hp).1
  obtain ⟨Fp, hFp⟩ : ∃ Fp, Fp = (Q.erase p).filter fun f => ({p, f} : Finset V) ∈ E := ⟨_, rfl⟩
  obtain ⟨Fq, hFq⟩ : ∃ Fq, Fq = (Q.erase p).filter fun f => ({q, f} : Finset V) ∈ E := ⟨_, rfl⟩
  have hmp : ∀ f, f ∈ Fp ↔ f ∈ Q.erase p ∧ ({p, f} : Finset V) ∈ E := by
    intro f
    rw [hFp, mem_filter]
  have hmq : ∀ f, f ∈ Fq ↔ f ∈ Q.erase p ∧ ({q, f} : Finset V) ∈ E := by
    intro f
    rw [hFq, mem_filter]
  have hun : Fp ∪ Fq = Q.erase p := by
    ext f
    rw [mem_union, hmp, hmq]
    constructor
    · rintro (h1 | h1) <;> exact h1.1
    · intro hf
      rcases (hnb f hf).2.2.2.2 with h1 | h1
      · exact Or.inl ⟨hf, h1⟩
      · exact Or.inr ⟨hf, h1⟩
  have hcp : Fp.card ≤ 2 := by
    have hdis : Disjoint Fp ({l₁, l₂, l₃} : Finset V) := by
      rw [disjoint_left]
      intro f hf
      exact (hnb f ((hmp f).mp hf).1).2.2.1
    have hpn : p ∉ Fp ∪ ({l₁, l₂, l₃} : Finset V) := by
      intro hm
      rcases mem_union.mp hm with h1 | h1
      · exact (mem_erase.mp ((hmp p).mp h1).1).1 rfl
      · exact h.p_notMem h1
    have hT : ∀ w ∈ Fp ∪ ({l₁, l₂, l₃} : Finset V), ({p, w} : Finset V) ∈ E := by
      intro w hw
      rcases mem_union.mp hw with h1 | h1
      · exact ((hmp w).mp h1).2
      · exact h.edge_p w h1
    have h1 := card_le_hdeg hpn hT
    rw [card_union_of_disjoint hdis, h.card_lows, h.degp] at h1
    omega
  have hcq : Fq.card ≤ 2 := by
    have hdis : Disjoint Fq ({l₁, l₂, l₃} : Finset V) := by
      rw [disjoint_left]
      intro f hf
      exact (hnb f ((hmq f).mp hf).1).2.2.1
    have hqn : q ∉ Fq ∪ ({l₁, l₂, l₃} : Finset V) := by
      intro hm
      rcases mem_union.mp hm with h1 | h1
      · exact (hnb q ((hmq q).mp h1).1).2.2.2.1 rfl
      · exact h.q_notMem h1
    have hT : ∀ w ∈ Fq ∪ ({l₁, l₂, l₃} : Finset V), ({q, w} : Finset V) ∈ E := by
      intro w hw
      rcases mem_union.mp hw with h1 | h1
      · exact ((hmq w).mp h1).2
      · exact h.edge_q w h1
    have h1 := card_le_hdeg hqn hT
    rw [card_union_of_disjoint hdis, h.card_lows, h.degq] at h1
    omega
  have h1 := card_union_add_card_inter Fp Fq
  rw [hun, hFs] at h1
  have hp2 : Fp.card = 2 := by omega
  have hq2 : Fq.card = 2 := by omega
  have hdisj : Disjoint Fp Fq := by
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    omega
  obtain ⟨f₁, f₂, hf12, hFp2⟩ := card_eq_two.mp hp2
  obtain ⟨g₁, g₂, hg12, hFq2⟩ := card_eq_two.mp hq2
  have hf1 : f₁ ∈ Fp := by rw [hFp2]; simp
  have hf2 : f₂ ∈ Fp := by rw [hFp2]; simp
  have hg1 : g₁ ∈ Fq := by rw [hFq2]; simp
  have hg2 : g₂ ∈ Fq := by rw [hFq2]; simp
  have hsub : ∀ a ∈ ({f₁, f₂, g₁, g₂} : Finset V), a ∈ Q.erase p := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with ha | ha | ha | ha <;> rw [ha]
    · exact ((hmp _).mp hf1).1
    · exact ((hmp _).mp hf2).1
    · exact ((hmq _).mp hg1).1
    · exact ((hmq _).mp hg2).1
  refine ⟨l₁, l₂, l₃, p, q, f₁, f₂, g₁, g₂, h.isO5 hf12 hg12
    (fun hh => disjoint_left.mp hdisj hf1 (by rw [hh]; exact hg1))
    (fun hh => disjoint_left.mp hdisj hf1 (by rw [hh]; exact hg2))
    (fun hh => disjoint_left.mp hdisj hf2 (by rw [hh]; exact hg1))
    (fun hh => disjoint_left.mp hdisj hf2 (by rw [hh]; exact hg2))
    (fun f hf => ?_) (fun a ha b hb hab => hin a (hsub a ha) b (hsub b hb) hab)
    ((hmp _).mp hf1).2 ((hmp _).mp hf2).2 ((hmq _).mp hg1).2 ((hmq _).mp hg2).2⟩
  obtain ⟨-, hd4, hfL, hfq, -⟩ := hnb f (hsub f hf)
  exact ⟨hd4, hfL, (mem_erase.mp (hsub f hf)).1, hfq⟩

end Step

/-- **The four-colour step.**  In a context with a `K₅` minus an edge on three lows and two
removable degree-five vertices, delete the lows and identify the two high vertices; a five-clique
or `O₅` component of the smaller context gives a five-clique or `O₅` component of `E`. -/
theorem four_colour_step (hC : Ctx E) {l₁ l₂ l₃ p q : V} (hK : K5Minus E l₁ l₂ l₃ p q)
    (IH : ∀ E' : Finset (Finset V), (verts E').card < (verts E).card → Ctx E' →
      (∃ v, Rem E' 4 v) → HasK5 E' ∨ HasO5 E') :
    HasK5 E ∨ HasO5 E := by
  have h := Cfg.of_K5Minus hC hK
  rcases IH _ h.card_verts' h.ctx' ⟨p, h.rem_p'⟩ with
    ⟨Q, hcard, hQ⟩ | ⟨t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂, hO⟩
  · by_cases hpQ : p ∈ Q
    · exact Or.inr (h.hasO5_of_k5 hcard hQ hpQ)
    · exact Or.inl ⟨Q, hcard, oclique_of_ident hQ hpQ⟩
  · exact Or.inr ⟨t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂, h.o5_lift hO⟩

end BK9.Hyper

end
