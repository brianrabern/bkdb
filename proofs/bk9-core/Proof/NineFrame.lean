import FullSlots

/-! # Naming the four low rows in the two last cases -/

namespace BK9.V3
open Finset SimpleGraph LowTriangle
variable {V : Type*} [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]
    {S T : Finset V} {x z l u r s v w : V}

/-- x,z are the terminal tips. l,u see x and r,s see z. -/
structure NineFrame (J : SimpleGraph V) [DecidableRel J.Adj] (S T : Finset V)
    (x z l u r s : V) : Prop where
  terminal : LowTriangle J S T x z
  size : S.card = 9
  first : anchors J (LowTriangle.rest S T x z) x = {l,u}
  second : anchors J (LowTriangle.rest S T x z) z = {r,s}
  lu : l ≠ u
  rs : r ≠ s

theorem LowTriangle.frame (d : LowTriangle J S T x z) (h : CriticalOn J S)
    (cap : ∀ v ∈ S, degIn J S v ≤ 5) (size : S.card = 9) :
    ∃ l u r s, NineFrame J S T x z l u r s := by
  classical
  obtain ⟨_,_,dx,dz,_⟩ := d.degrees h (cap _ d.hx) (cap _ d.hy)
  obtain ⟨l,u,lu,fst⟩ := card_eq_two.mp dx
  obtain ⟨r,s,rs,snd⟩ := card_eq_two.mp dz
  exact ⟨l,u,r,s,d,size,fst,snd,lu,rs⟩

namespace NineFrame
variable (f : NineFrame J S T x z l u r s) (h : CriticalOn J S)
include f

theorem turn : NineFrame J S T z x r s l u := by
  refine ⟨f.terminal.swap,f.size,?_,?_,f.rs,f.lu⟩
  · simpa only [LowTriangle.rest,insert_comm x z] using f.second
  · simpa only [LowTriangle.rest,insert_comm x z] using f.first

theorem swap_left : NineFrame J S T x z u l r s :=
  ⟨f.terminal,f.size,by rw [f.first,pair_comm],f.second,f.lu.symm,f.rs⟩

theorem swap_right : NineFrame J S T x z l u s r :=
  ⟨f.terminal,f.size,f.first,by rw [f.second,pair_comm],f.lu,f.rs.symm⟩

theorem left : l ∈ LowTriangle.rest S T x z ∧ J.Adj x l :=
  mem_anchors.mp (show l ∈ anchors J (LowTriangle.rest S T x z) x by rw [f.first]; simp)

theorem right : r ∈ LowTriangle.rest S T x z ∧ J.Adj z r :=
  mem_anchors.mp (show r ∈ anchors J (LowTriangle.rest S T x z) z by rw [f.second]; simp)

include h

theorem lr : l ≠ r := by
  intro eq
  exact (f.terminal.reverse_join h).separate _ f.left.1 f.left.2 (eq.symm ▸ f.right.2)

theorem all_rows : LowTriangle.rest S T x z = {l,u,r,s} := by
  have low := f.terminal.low_four h f.size
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset f.left.1 (insert_subset f.swap_left.left.1
      (insert_subset f.right.1 (singleton_subset_iff.mpr f.swap_right.right.1)))
  · rw [low.1,card_eq_four.mpr ⟨_,_,_,_,f.lu,f.lr h,f.swap_right.lr h,
      f.swap_left.lr h,f.swap_left.swap_right.lr h,f.rs,rfl⟩]

theorem adjacent : J.Adj l r :=
  (f.terminal.low_four h f.size).2.1 _ f.left.1 _ f.right.1 (f.lr h)

end NineFrame
end BK9.V3
