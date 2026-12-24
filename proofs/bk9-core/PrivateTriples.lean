import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
The two minimizations in the independent-low, four-clique case of
Conjecture 12.1. A row is one high clique. Its current entry is the set of
two low neighbors of the high chosen for color four.
-/

namespace PrivateTriples
open Finset
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
  {G C : Finset I} {a b : I → Finset V}

def used (G : Finset I) (a : I → Finset V) := G.biUnion a

noncomputable def single (G : Finset I) (a : I → Finset V) :=
  by classical exact (used G a).filter fun v => ∃! i, i ∈ G ∧ v ∈ a i

omit [DecidableEq I] in
theorem mem_single {v : V} :
    v ∈ single G a ↔ ∃! i, i ∈ G ∧ v ∈ a i := by
  classical
  rw [single, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_biUnion.mpr ⟨h.choose, h.choose_spec.1⟩, h⟩⟩

omit [DecidableEq I] in
theorem subset_used : single G a ⊆ used G a := by
  classical
  exact filter_subset _ _

def swapRows (a b : I → Finset V) (T : Finset I) (i : I) :=
  if i ∈ T then b i else a i

/-- We only require optimality against switching any subset of the specified rows. -/
def Optimal (G C : Finset I) (a b : I → Finset V) : Prop :=
  ∀ T ⊆ C, (used G a).card ≤ (used G (swapRows a b T)).card ∧
    (used G (swapRows a b T) = used G a →
      (single G a).card ≤ (single G (swapRows a b T)).card)

variable (sub : C ⊆ G) (two : ∀ i ∈ G, (a i).card = 2)
  (opt : Optimal G C a b) (alt : ∀ i ∈ C, (b i).card = 2 ∧
    b i ⊆ single G a ∧ Disjoint (a i) (b i))

include opt alt in
theorem unchanged {T : Finset I} (hT : T ⊆ C) :
    used G (swapRows a b T) = used G a := by
  apply eq_of_subset_of_card_le _ (opt T hT).1
  intro v hv
  obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hv
  unfold swapRows at hv
  split at hv
  · exact subset_used ((alt i (hT ‹i ∈ T›)).2.1 hv)
  · exact mem_biUnion.mpr ⟨i, hi, hv⟩

include sub opt alt in
theorem outside {i : I} (hi : i ∈ C) : Disjoint (a i) (single G a) := by
  apply disjoint_left.mpr
  intro v h hsingle
  obtain ⟨j, hj, hv⟩ := mem_biUnion.mp
    (show v ∈ used G (swapRows a b {i}) from by
      rw [unchanged opt alt (singleton_subset_iff.mpr hi)]
      exact subset_used hsingle)
  by_cases he : j = i
  · subst j
    exact disjoint_left.mp (alt i hi).2.2 h (by simpa [swapRows] using hv)
  · exact he ((mem_single.mp hsingle).unique
      ⟨hj, by simpa [swapRows,he] using hv⟩ ⟨sub hi,h⟩)

include sub two opt alt in
theorem newly_single {i : I} (hi : i ∈ C) :
    a i ⊆ single G (swapRows a b {i}) := by
  let S := single G (swapRows a b {i})
  have hs : S ⊆ (single G a \ b i) ∪ a i := by
    intro v hv
    by_cases h : v ∈ a i
    · exact mem_union_right _ h
    obtain ⟨j,⟨hj,hv'⟩,uniq⟩ := mem_single.mp hv
    have miss : v ∉ b i := by
      intro hb
      obtain ⟨k,⟨hk,hk'⟩,_⟩ := mem_single.mp ((alt i hi).2.1 hb)
      have ne : k ≠ i := by rintro rfl; contradiction
      exact ne ((uniq k ⟨hk,by simpa [swapRows,ne] using hk'⟩).trans
        (uniq i ⟨sub hi,by simpa [swapRows] using hb⟩).symm)
    have ne : j ≠ i := by rintro rfl; exact miss (by simpa [swapRows] using hv')
    refine mem_union_left _ (mem_sdiff.mpr ⟨mem_single.mpr
      ⟨j,⟨hj,by simpa [swapRows,ne] using hv'⟩,?_⟩,miss⟩)
    rintro k ⟨hk,hk'⟩
    have nk : k ≠ i := by rintro rfl; contradiction
    exact uniq k ⟨hk,by simpa [swapRows,nk] using hk'⟩
  have hT := singleton_subset_iff.mpr hi
  have lower := (opt {i} hT).2 (unchanged opt alt hT)
  have he := card_sdiff_add_card_eq_card (alt i hi).2.1
  rw [(alt i hi).1] at he
  have hsize := card_union_le (single G a \ b i) (a i)
  rw [two i (sub hi)] at hsize
  have eq := eq_of_subset_of_card_le hs (by unfold S; omega)
  change a i ⊆ S
  rw [eq]
  exact subset_union_right

include sub two opt alt in
theorem disjoint_old : (C : Set I).PairwiseDisjoint a := by
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro v hvi hvj
  have hu := mem_single.mp (newly_single sub two opt alt hi hvi)
  have hk : v ∉ b i := disjoint_left.mp (alt i hi).2.2 hvi
  obtain ⟨k,hkG,hkv⟩ := mem_biUnion.mp
    (show v ∈ used G (swapRows a b {i,j}) from by
      rw [unchanged opt alt (T := {i,j}) (insert_subset hi (singleton_subset_iff.mpr hj))]
      exact mem_biUnion.mpr ⟨i,sub hi,hvi⟩)
  have ni : k ≠ i := by rintro rfl; exact hk (by simpa [swapRows] using hkv)
  have nj : k ≠ j := by
    rintro rfl
    exact disjoint_left.mp (alt k hj).2.2 hvj (by simpa [swapRows] using hkv)
  exact nj (hu.unique ⟨hkG,by simpa [swapRows,ni,nj] using hkv⟩
    ⟨sub hj,by simpa [swapRows,ne.symm] using hvj⟩)

include sub two opt alt in
theorem packing : (single G a).card + 4 * C.card ≤ 2 * G.card := by
  have dj : Disjoint (single G a) (C.biUnion a) := by
    apply disjoint_left.mpr
    intro v h hs
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hs
    exact disjoint_left.mp (outside sub opt alt hi) hvi h
  have le : single G a ∪ C.biUnion a ⊆ (G \ C).biUnion a := by
    intro v hv
    have h : v ∈ used G a := by
      rcases mem_union.mp hv with h|h
      · exact subset_used h
      obtain ⟨i, hi, hv⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨i,sub hi,hv⟩
    have h' : v ∈ used G (swapRows a b C) := by rw [unchanged opt alt (Subset.refl _)]; exact h
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp h'
    by_cases hC : i ∈ C
    · have hs := (alt i hC).2.1 (show v ∈ b i by simpa [swapRows,hC] using ha)
      obtain ⟨k,⟨hk,hkv⟩,_⟩ := mem_single.mp hs
      have nk : k ∉ C := fun h => disjoint_left.mp (outside sub opt alt h) hkv hs
      exact mem_biUnion.mpr ⟨k,mem_sdiff.mpr ⟨hk,nk⟩,hkv⟩
    exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,hC⟩,by simpa [swapRows,hC] using ha⟩
  have count := (card_le_card le).trans card_biUnion_le
  rw [card_union_of_disjoint dj, card_biUnion (disjoint_old sub two opt alt),
    sum_const_nat (m := 2) (fun i hi => two i (sub hi)),
    sum_const_nat (m := 2) (fun i hi => two i (mem_sdiff.mp hi).1)] at count
  have := card_sdiff_add_card_eq_card sub
  omega

/-- A numerical consequence of the critical graph density bound, the
incidence counts, and the finite checks. The argument below uses no search. -/
theorem lower_bound {t q p c m n e : ℕ}
    (vertices : n + q = p + 3*t) (edges : e + 2*q = 3*p + 3*t)
    (density : 5*n ≤ 3*e + 2)
    (contacts : 3*p ≤ 3*(t-c) + 6*c) (active : c ≤ t)
    (pack : p + 4*c ≤ 2*m)
    (small : 6 ≤ t)
    (exception : t = 6 → p = 9 → c ≠ 3)
    (exceptionSeven : t = 7 → p = 10 → c ≠ 3) :
    13 ≤ m := by omega

include sub two opt alt in
/-- Every private core needs room both for its triples and for the old
endpoints of every group that can change to two private endpoints. -/
theorem core_bound {P : Finset V} (priv : P ⊆ single G a)
    {t q n e : ℕ}
    (vertices : n + q = P.card + 3*t) (edges : e + 2*q = 3*P.card + 3*t)
    (density : 5*n ≤ 3*e + 2)
    (contacts : 3*P.card ≤ 3*(t-C.card) + 6*C.card) (active : C.card ≤ t)
    (small : 6 ≤ t)
    (exception : t = 6 → P.card = 9 → C.card ≠ 3)
    (exceptionSeven : t = 7 → P.card = 10 → C.card ≠ 3) :
    13 ≤ G.card ∧ 7*t ≤ 4*G.card + 5 ∧ 6*t ≤ 4*P.card + 2 := by
  have le := card_le_card priv
  have bound := packing sub two opt alt
  have size := lower_bound (m := G.card) vertices edges density contacts active
    (by omega) small exception exceptionSeven
  omega

include sub two opt alt in
/-- Stronger bound after the six-group check and the restricted checks
for seven and eight groups in TRIANGLE_EXCHANGES.md. -/
theorem extended_bound {P : Finset V} (priv : P ⊆ single G a)
    {t q n e : ℕ}
    (vertices : n + q = P.card + 3*t) (edges : e + 2*q = 3*P.card + 3*t)
    (density : 5*n ≤ 3*e + 2)
    (contacts : 3*P.card ≤ 3*(t-C.card) + 6*C.card) (active : C.card ≤ t)
    (small : 7 ≤ t)
    (seven : t = 7 → P.card = 10 → C.card ≠ 3 ∧ C.card ≠ 4)
    (sevenMore : t = 7 → P.card = 11 → C.card ≠ 4)
    (eight : t = 8 → P.card = 12 → C.card ≠ 4) :
    15 ≤ G.card := by
  have le := card_le_card priv
  have bound := packing sub two opt alt
  omega

#print axioms extended_bound
#print axioms packing
#print axioms core_bound
end PrivateTriples
