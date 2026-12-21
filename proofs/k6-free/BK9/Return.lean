import BK9.Hypergraph

/-!
# Interface for the returning argument

* `mark_both_nbrs`: a nonempty part `I` of a mark that is closed except at one vertex `h ∉ I`
  contains both neighbours of `h`.  (If it contained neither, the mark would split; if exactly one,
  flipping the two colours on `I` would free a colour at `h`.)
* `RetInput E`: what the walk produces.  A low split `(x, A, B)`, the two neighbours `z, z'` of
  `x` on the mark of `A` with `z` low, and a low `y` on the side `B` adjacent to `z` and `z'`.
* `K5Minus E l₁ l₂ l₃ p q`: three pairwise adjacent lows, each adjacent to the two highs `p, q`.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- Let `I` be a nonempty set of vertices of the mark of `F`, not containing the mark vertex `h`,
such that every edge of `F` that meets `I` and avoids `h` lies inside `I`.  Then every neighbour
of `h` lies in `I`. -/
theorem mark_both_nbrs {F : Finset (Finset V)} (hwf : WF F) (hF : ¬ HCol F 2)
    (hopt : ∀ u, Rem F 2 u → hdeg F u ≤ 2) {h : V} (hh : h ∈ markOf F) {I : Finset V}
    (hI : I ⊆ markOf F) (hhI : h ∉ I) (hne : I.Nonempty)
    (hcl : ∀ e ∈ F, h ∉ e → (∃ u ∈ e, u ∈ I) → e ⊆ I) {a : V}
    (ha : ({h, a} : Finset V) ∈ F) (hah : a ≠ h) : a ∈ I := by
  obtain ⟨p, q, hpq, hph, hqh, -, -, hp, hq, hall⟩ := markOf_pair hwf hF hopt hh
  obtain ⟨c, hc1, hc2⟩ := (mem_markOf hwf hF).mp hh
  -- the two neighbours of `h` have different colours in every colouring of `F - h`
  have hdiff : ∀ c : V → ℕ, (∀ v, c v < 2) →
      (∀ e ∈ del F h, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y) → c p ≠ c q := by
    intro c hc1 hc2 heq
    have hlt : 1 - c p < 2 := by omega
    refine hF (hcol_of_free hc1 hc2 hlt fun e he hhe => ?_)
    rcases hall e he hhe with rfl | rfl
    · exact ⟨p, by simp, hph, by have := hc1 p; omega⟩
    · exact ⟨q, by simp, hqh, by have := hc1 p; have := hc1 q; omega⟩
  -- neither neighbour in `I`: the mark splits
  have hsome : p ∈ I ∨ q ∈ I := by
    by_contra hnone
    push Not at hnone
    obtain ⟨w, hw⟩ := hne
    obtain ⟨c₂, h21, h22⟩ := (mem_markOf hwf hF).mp (hI hw)
    have hclosed : ∀ e ∈ F, (∃ u ∈ e, u ∈ I) → e ⊆ I := by
      intro e he hmeet
      refine hcl e he (fun hhe => ?_) hmeet
      obtain ⟨u, hue, hu⟩ := hmeet
      rcases hall e he hhe with rfl | rfl
      · rcases mem_insert.mp hue with rfl | h'
        · exact hhI hu
        · exact hnone.1 (mem_singleton.mp h' ▸ hu)
      · rcases mem_insert.mp hue with rfl | h'
        · exact hhI hu
        · exact hnone.2 (mem_singleton.mp h' ▸ hu)
    refine hF ⟨fun v => if v ∈ I then c v else c₂ v, fun v => ?_, fun e he => ?_⟩
    · by_cases hv : v ∈ I
      · simp only [hv, ite_true]; exact hc1 v
      · simp only [hv, ite_false]; exact h21 v
    · by_cases hmeet : ∃ u ∈ e, u ∈ I
      · have hsub := hclosed e he hmeet
        have hhe : h ∉ e := fun hhe => hhI (hsub hhe)
        obtain ⟨x, hx, y, hy, hxy⟩ := hc2 e (mem_del.mpr ⟨he, hhe⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        simp only [hsub hx, hsub hy, ite_true]
        exact hxy
      · push Not at hmeet
        have hwe : w ∉ e := fun hwe => hmeet w hwe hw
        obtain ⟨x, hx, y, hy, hxy⟩ := h22 e (mem_del.mpr ⟨he, hwe⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        simp only [hmeet x hx, hmeet y hy, ite_false]
        exact hxy
  -- exactly one neighbour in `I`: flip the colours on `I`
  have hboth : p ∈ I ∧ q ∈ I := by
    by_contra hnot
    have hflip : ∀ e ∈ del F h, ∃ x ∈ e, ∃ y ∈ e,
        (if x ∈ I then 1 - c x else c x) ≠ (if y ∈ I then 1 - c y else c y) := by
      intro e he
      obtain ⟨heF, hhe⟩ := mem_del.mp he
      obtain ⟨x, hx, y, hy, hxy⟩ := hc2 e he
      refine ⟨x, hx, y, hy, ?_⟩
      by_cases hmeet : ∃ u ∈ e, u ∈ I
      · have hsub := hcl e heF hhe hmeet
        simp only [hsub hx, hsub hy, ite_true]
        have := hc1 x
        have := hc1 y
        omega
      · push Not at hmeet
        simp only [hmeet x hx, hmeet y hy, ite_false]
        exact hxy
    have hbd : ∀ v, (if v ∈ I then 1 - c v else c v) < 2 := by
      intro v
      have := hc1 v
      split_ifs <;> omega
    have h1 := hdiff c hc1 hc2
    have h2 := hdiff (fun v => if v ∈ I then 1 - c v else c v) hbd hflip
    have hp1 := hc1 p
    have hq1 := hc1 q
    rcases hsome with hpI | hqI
    · have hqI : q ∉ I := fun hqI => hnot ⟨hpI, hqI⟩
      simp only [hpI, hqI, ite_true, ite_false] at h2
      omega
    · have hpI : p ∉ I := fun hpI => hnot ⟨hpI, hqI⟩
      simp only [hpI, hqI, ite_true, ite_false] at h2
      omega
  have hmem : ({h, a} : Finset V) = {h, p} ∨ ({h, a} : Finset V) = {h, q} := hall _ ha (by simp)
  have haux : ∀ r : V, ({h, a} : Finset V) = {h, r} → a = r := by
    intro r hr
    have : a ∈ ({h, r} : Finset V) := hr ▸ (by simp)
    rcases mem_insert.mp this with h' | h'
    · exact absurd h' hah
    · exact mem_singleton.mp h'
  rcases hmem with h' | h'
  · exact haux p h' ▸ hboth.1
  · exact haux q h' ▸ hboth.2

/-- **Output of the walk.**  A low split `(x, A, B)`; the two neighbours `z, z'` of `x` on the
mark of the side `A`, with `z` low; and a low vertex `y` of the side `B` adjacent to both. -/
def RetInput (E : Finset (Finset V)) : Prop :=
  ∃ x A B z z' y, LowSplit E x A B ∧
    z ∈ smark E x A ∧ Low E z ∧ z ≠ x ∧ ({x, z} : Finset V) ∈ E ∧
    z' ∈ smark E x A ∧ z' ≠ x ∧ z' ≠ z ∧ ({x, z'} : Finset V) ∈ E ∧
    Low E y ∧ y ∈ B ∧ ({y, z} : Finset V) ∈ E ∧ ({y, z'} : Finset V) ∈ E

/-- `K₅` minus an edge: lows `l₁, l₂, l₃` pairwise adjacent, each adjacent to the removable
degree-five vertices `p ≠ q`. -/
def K5Minus (E : Finset (Finset V)) (l₁ l₂ l₃ p q : V) : Prop :=
  Low E l₁ ∧ Low E l₂ ∧ Low E l₃ ∧ Rem E 4 p ∧ hdeg E p = 5 ∧ Rem E 4 q ∧ hdeg E q = 5 ∧ p ≠ q ∧
    ({l₁, l₂} : Finset V) ∈ E ∧ ({l₁, l₃} : Finset V) ∈ E ∧ ({l₂, l₃} : Finset V) ∈ E ∧
    ({l₁, p} : Finset V) ∈ E ∧ ({l₂, p} : Finset V) ∈ E ∧ ({l₃, p} : Finset V) ∈ E ∧
    ({l₁, q} : Finset V) ∈ E ∧ ({l₂, q} : Finset V) ∈ E ∧ ({l₃, q} : Finset V) ∈ E

end BK9.Hyper

/-!
# The walk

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

/-!
# The returning argument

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
