import OrdinaryRows

/-! # Intersections with another terminal at a low candidate, XV §6 -/

namespace BK9.V3.Slots.UnmarkedSide
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    {s t : A} {S T W U : Finset V} {P : Finset (Finset V)}
    {x z l u r v y a b c : V} {X Z n : N} {M : MovingFamily G F}
    (f : UnmarkedSide M s J S T x z l u r v X Z)
    (hl : l ∈ F.family.occupied s X) (two : F.family.occupancy X = 2)
    (e : EndPlacement M) (occ : M.occurs t I W P) (d : LowTriangle I W U l y)
include f occ d

theorem extra_row (ha : a ∈ ({u,r,v} : Finset V)) (au : a ∈ U)
    (hb : b ∈ ({u,r,v} : Finset V)) (bu : b ∈ U) (ab : a ≠ b)
    (cu : c ∈ U) (out : c ∉ ({u,r,v} : Finset V)) :
    WitnessExtraContact G (F.H s) J S a c := by
  obtain ⟨sub,fixed⟩ := M.pair_fixed occ d s
  have w := (M.inputs occ).witness
  refine ⟨(mem_anchors.mp (sub cu)).1,w.edges (d.clique _ au _ cu
    (fun eq => out (eq ▸ ha))),?_,.inr ⟨b,mem_erase.mpr ⟨ab.symm,
    (f.in_rows (mem_insert_of_mem hb)).1⟩,w.edges (d.clique _ cu _ bu
    (fun eq => out (eq.symm ▸ hb)))⟩⟩
  intro adj
  obtain ⟨cs,ac⟩ := mem_anchors.mp adj
  have row := f.row_contacts (mem_insert_of_mem ha) ac cs
  rw [mem_insert,mem_insert,mem_insert] at row
  rcases row with rfl | rfl | rfl | hit
  · exact fixed _ cu X f.left
  · exact fixed _ cu Z f.right
  · exact d.x_out cu
  · exact out hit

theorem extra_red (label : insert y U ∈ P)
    (ha : a ∈ ({u,r,v} : Finset V)) (au : a ∈ U)
    (hb : b ∈ ({u,r,v} : Finset V)) (bu : b ∈ U) (ab : a ≠ b) :
    WitnessExtraContact G (F.H s) J S a y := by
  have w := (M.inputs occ).witness
  have off (n) : y ∉ F.family.pool n := (M.inputs occ).fixed label (mem_insert_self ..)
  refine ⟨(F.fixed_H off t s).mp (w.sub d.hy),w.edges (d.second _ au).symm,?_,
    .inr ⟨b,mem_erase.mpr ⟨ab.symm,(f.in_rows (mem_insert_of_mem hb)).1⟩,w.edges (d.second _ bu)⟩⟩
  intro adj
  obtain ⟨ys,ay⟩ := mem_anchors.mp adj
  have row := f.row_contacts (mem_insert_of_mem ha) ay ys
  rw [mem_insert,mem_insert,mem_insert] at row
  rcases row with rfl | rfl | h | hit
  · exact off X f.left
  · exact off Z f.right
  · exact d.ne h.symm
  · exact (M.apart (show M.pair t l y from ⟨I,_,W,P,U,occ,d⟩)).2
      (mem_anchors.mp (f.outer hit).2).2

include hl two e

theorem overlap : 2 ≤ (U ∩ {u,r,v}).card := by
  obtain ⟨sub,fixed⟩ := M.pair_fixed occ d s
  have := f.extra_bound hl two e sub (Finset.disjoint_left.mpr fun _ hu => fixed _ hu X)
  have := card_sdiff_add_card_inter U ({u,r,v} : Finset V)
  have := d.size
  omega

theorem red_triangle (label : insert y U ∈ P) : U = {u,r,v} := by
  obtain ⟨Q,sub,size⟩ := exists_subset_card_eq (f.overlap hl two e occ d)
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp size
  subst Q
  obtain ⟨au,ha⟩ := mem_inter.mp (sub (mem_insert_self ..))
  obtain ⟨bu,hb⟩ := mem_inter.mp (sub (mem_insert_of_mem (mem_singleton_self ..)))
  have spare := f.extra_red occ d label ha au hb bu ab
  apply eq_of_subset_of_card_le _ (by rw [d.size,f.triple])
  intro c cu
  by_contra out
  have other := f.extra_row occ d ha au hb bu ab cu out
  obtain ⟨B,mn⟩ := M.primary s
  have w := (M.inputs f.occurs).witness
  have eq := w.only_spare mn (M.bound a) (f.in_rows (mem_insert_of_mem ha)).1 spare other
  exact d.y_out (eq ▸ cu)

theorem if_missing (miss : u ∉ U) : ∃ c, c ∉ ({u,r,v} : Finset V) ∧ U = {r,v,c} := by
  have sub : U ∩ {u,r,v} ⊆ ({r,v} : Finset V) := by
    intro a ha
    obtain ⟨au,at'⟩ := mem_inter.mp ha
    exact (mem_insert.mp at').resolve_left (fun eq => miss (eq ▸ au))
  have eq := eq_of_subset_of_card_le sub (by rw [card_pair f.frame.rs]; exact f.overlap hl two e occ d)
  have inc : ({r,v} : Finset V) ⊆ U := eq ▸ inter_subset_left
  obtain ⟨c,cu,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r,v} : Finset V).card < U.card by rw [card_pair f.frame.rs,d.size]; decide)
  simp only [mem_insert,mem_singleton,not_or] at out
  have ne : c ≠ u := fun eq => miss (eq ▸ cu)
  refine ⟨c,by simp [ne,out],?_⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset (inc (mem_insert_self ..)) (insert_subset
    (inc (mem_insert_of_mem (mem_singleton_self ..))) (singleton_subset_iff.mpr cu)))
  rw [d.size,card_eq_three.mpr ⟨_,_,_,f.frame.rs,Ne.symm out.1,Ne.symm out.2,rfl⟩]

end BK9.V3.Slots.UnmarkedSide
