import AgreementShared

/-! Recombine independently chosen color columns in degree-list
obstructions. First recover the list size at a missing vertex. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed Function
namespace Column
variable {B : Finset V} {w : V → ℤ} {F : ℕ → V → Finset ℕ}

def diag (F : ℕ → V → Finset ℕ) (i : V) := (range 4).filter fun k => k ∈ F k i

noncomputable def part (G : SimpleGraph V) (A : Finset V) (z : V)
    (F : ℕ → V → Finset ℕ) (k : ℕ) := restrictAt G A (F k) z

omit [Fintype V] [DecidableRel G.Adj] in
theorem partAway (ne : i ≠ z) : diag (part G A z F) i = diag F i := by
  simp [diag,part,restrictAt,ne]

omit [Fintype V] in
theorem diagUnion (p : SplitAt G D A B z) (s : ∀ k, Stuck G D (F k)) :
    diag F z = diag (part G A z F) z ∪ diag (part G B z F) z := by
  ext k
  simp only [diag,mem_filter,part,restrictAt,update_self,← partition p (s k).no,mem_union]
  tauto

omit [Fintype V] in
theorem diagAdd (p : SplitAt G D A B z) (cn : ConnOn G D) (s : ∀ k, Stuck G D (F k)) :
    #(diag F z) = #(diag (part G A z F) z) + #(diag (part G B z F) z) := by
  rw [diagUnion p s,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro k a b
  simp only [diag,mem_filter,part,restrictAt,update_self] at a b
  exact Finset.disjoint_left.mp (exactSplit p cn (s k).room (s k).no).1 a.2 b.2

def Sized (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :=
  ∀ (F : ℕ → V → Finset ℕ), (∀ k, Stuck G D (F k)) → ∀ v ∈ D,
    (∀ i ∈ D, i ≠ v → #(diag F i) = degIn G D i) → #(diag F v) = degIn G D v

omit [Fintype V] in
theorem passSize (p : SplitAt G D A B z) (cn : ConnOn G D)
    (l : Sized G A) (r : Sized G B) (s : ∀ k, Stuck G D (F k)) (m : v ∈ A)
    (e : ∀ i ∈ D, i ≠ v → #(diag F i) = degIn G D i) :
    #(diag F v) = degIn G D v := by
  have right := r (part G B z F) (fun k => (s k).side p.rev cn) z p.rev.mem (by
    intro i a d
    have ne : i ≠ v := by
      rintro rfl
      have h := mem_inter.mpr ⟨m,a⟩
      rw [p.meet,mem_singleton] at h
      exact d h
    rw [partAway d,away p.rev a d,e _ (p.rev.sub a) ne])
  have add := diagAdd p cn s
  have deg := p.deg
  have left := l (part G A z F) (fun k => (s k).side p cn) v m (by
    intro i a d
    by_cases h : i = z
    · subst i
      have := e _ (p.sub p.mem) d
      omega
    rw [partAway h,away p a h,e _ (p.sub a) d])
  by_cases h : v = z
  · subst v; omega
  rwa [partAway h,away p m h] at left

omit [Fintype V] in
theorem sized (t : Balanced G w D) : Sized G D := by
  induction t with
  | point x =>
    intro F s v m _
    rw [mem_singleton.mp m]
    have e : diag F x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k n
      have b : Binary.Bad G {x} (F k) := ⟨(s k).room,(s k).no⟩
      have := (mem_filter.mp n).2
      rw [b.empty] at this
      exact notMem_empty _ this
    have c : ConnOn G {x} := fun i a j b => by rw [mem_singleton.mp a,mem_singleton.mp b]
    have b : Binary.Bad G {x} (F 0) := ⟨(s 0).room,(s 0).no⟩
    rw [e,← (s 0).value x c (mem_singleton_self _),b.empty]
  | @block T ne two _ =>
    intro F s v m e
    by_cases big : 1 < T.card
    · obtain ⟨j,n,d⟩ := exists_mem_ne big v
      have eq (k : ℕ) : F k v = F k j := by
        obtain ⟨_,u⟩ := lists_equal two ne (s k).room (s k).no
        exact (u v m).1.trans (u j n).1.symm
      have same : diag F v = diag F j := by ext k; simp only [diag,mem_filter,eq]
      rw [same,e _ n d,← (s 0).value _ two.1 m,← (s 0).value _ two.1 n,eq]
    have one : T = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
      (by simpa using Nat.le_of_not_gt big)).symm
    subst T
    have zero (k) : F k v = ∅ := Binary.Bad.empty ⟨(s k).room,(s k).no⟩
    rw [← (s 0).value v two.1 m,zero]
    simp [diag,zero]
  | @cut T A B z p a b l r =>
    intro F s v m e
    have cn := (Balanced.cut p a b).conn
    rw [← p.join] at m
    rcases mem_union.mp m with m|m
    · exact passSize p cn l r s m e
    exact passSize p.rev cn r l s m e

end Column
end BK9.V3.Agreement
