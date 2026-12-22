import Hyper.K5Minus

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
