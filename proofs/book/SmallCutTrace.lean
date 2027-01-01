import NoBridge

/-! # Small cuts on a closed shuffle

Inspired by Wang's cycle-rank proof, Lemma 3.1 (Zenodo 25858837).
Count oriented cuts of size at most k, including empty shores.
There is no optimization hypothesis on the side or its complement.
-/
namespace ThreeEdges.SmallCuts
open Finset SimpleGraph BK9 BK9.V3 Relation
variable {V : Type} [DecidableEq V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {S A B T W : Finset V} {x y : V} {k : ℕ}

def shores (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (k : ℕ) :=
  S.powerset.filter fun A => crossing G A (S \ A) ≤ k

theorem mem : A ∈ shores G S k ↔ A ⊆ S ∧ crossing G A (S \ A) ≤ k := by
  simp only [shores,mem_filter,mem_powerset]

def trace (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) (k : ℕ) :=
  (shores G (insert x S) k).image (fun A => A.erase x)

theorem options (out : x ∉ S) :
    A ∈ trace G S x k ↔ A ⊆ S ∧
      crossing G A (S \ A) + min (degIn G A x) (degIn G (S \ A) x) ≤ k := by
  have a (sub : A ⊆ S) : insert x A ∈ shores G (insert x S) k ↔
      crossing G A (S \ A) + degIn G (S \ A) x ≤ k := by
    have eq : insert x S \ insert x A = S \ A := by
      ext v
      by_cases h : v = x
      · simp [h,out]
      simp [h]
    rw [mem,eq, and_iff_right (insert_subset_insert x sub),crossing_comm G (insert x A),
      crossing_comm G A,crossing,sum_insert (fun h => out (sub h)),add_comm]
    rfl
  have b (sub : A ⊆ S) : A ∈ shores G (insert x S) k ↔
      crossing G A (S \ A) + degIn G A x ≤ k := by
    have eq : insert x S \ A = insert x (S \ A) := by
      ext v
      by_cases h : v = x
      · simp [h,show x ∉ A from fun h => out (sub h)]
      simp [h]
    rw [mem,eq,and_iff_right (sub.trans (subset_insert ..)),crossing,
      sum_insert (fun h => out (mem_sdiff.mp h).1),add_comm]
    rfl
  constructor
  · intro h
    obtain ⟨U,i,rfl⟩ := mem_image.mp h
    have sub : U.erase x ⊆ S := by
      intro v l
      obtain ⟨n,j⟩ := mem_erase.mp l
      exact (mem_insert.mp ((mem.mp i).1 j)).resolve_left n
    refine ⟨sub,?_⟩
    by_cases u : x ∈ U
    · have := (a sub).mp (by rwa [insert_erase u])
      omega
    have := (b sub).mp (by rwa [erase_eq_of_notMem u])
    omega
  rintro ⟨sub,l⟩
  have n : x ∉ A := fun i => out (sub i)
  by_cases d : degIn G A x ≤ degIn G (S \ A) x
  · exact mem_image.mpr ⟨A,(b sub).mpr (by omega),erase_eq_of_notMem n⟩
  exact mem_image.mpr ⟨insert x A,(a sub).mpr (by omega),erase_insert n⟩

theorem restrict (out : x ∉ S) : trace G S x k ⊆ shores G S k := by
  intro A h
  obtain ⟨s,l⟩ := (options out).mp h
  exact mem.mpr ⟨s,by omega⟩

private theorem heavy (out : x ∉ S) (big : 2*k < degIn G S x)
    (h : A ∈ shores G (insert x S) k) : x ∈ A ↔ k < degIn G (A.erase x) x := by
  obtain ⟨sub,l⟩ := mem.mp h
  by_cases i : x ∈ A
  · have eq : S = A.erase x ∪ (insert x S \ A) := by
      ext v
      by_cases e : v = x
      · simp [e,i,out]
      have := fun a => (mem_insert.mp (sub (a : v ∈ A))).resolve_left e
      simp only [mem_union,mem_erase,mem_sdiff,mem_insert,e]
      tauto
    have d : Disjoint (A.erase x) (insert x S \ A) := disjoint_sdiff.mono_left (erase_subset ..)
    rw [eq,degIn_union d] at big
    rw [crossing_comm] at l
    have := (single_le_sum (f := fun v => degIn G (insert x S \ A) v)
      (fun _ _ => Nat.zero_le _) i).trans l
    exact iff_of_true i (by omega)
  rw [erase_eq_of_notMem i]
  have := (single_le_sum (f := fun v => degIn G A v) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_insert_self x S,i⟩)).trans l
  exact iff_of_false i (by omega)

theorem count (out : x ∉ S) (big : 2*k < degIn G S x) :
    (trace G S x k).card = (shores G (insert x S) k).card := by
  apply card_image_iff.mpr
  intro A h B l eq
  change A.erase x = B.erase x at eq
  have t := heavy out big h
  rw [eq,← heavy out big l] at t
  ext v
  by_cases e : v = x
  · exact e ▸ t
  simpa [e] using (show v ∈ A.erase x ↔ v ∈ B.erase x by rw [eq])

end ThreeEdges.SmallCuts
