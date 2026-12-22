import MakeMarked

/-! # Exact rows of the marked thirteen in its original witness -/

namespace BK9.V3.MarkedLayout
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj] {S T U : Finset V}
    {P : Finset (Finset V)} {p y x z a b c i j k u : V}
    (f : MarkedLayout J S P U T p y x z a b c)
include f

theorem pa : J.Adj p a :=
  (mem_anchors.mp (show a ∈ anchors J S p by rw [f.q]; simp)).2

theorem yc : J.Adj y c :=
  (mem_anchors.mp (show c ∈ anchors J S y by rw [f.mate]; simp)).2

theorem dp (crit : CriticalOn J S) (cap : ∀ v ∈ S, degIn J S v ≤ 5) : HighAt J S p := by
  classical
  exact (f.fresh.tip_high crit cap).1

theorem low_ne (hu : u ∈ ({a,b,c} : Finset V)) (hi : HighAt J S i) : u ≠ i := by
  rintro rfl
  have := (mem_filter.mp (f.low hu)).2
  have := hi.2
  omega

theorem left_ne : a ≠ x := f.low_ne (by simp) f.dx.1

theorem right_ne : a ≠ z := f.low_ne (by simp) f.dz.1

theorem z_out : z ∉ T := fun h => f.dz.2 _ f.label (mem_insert_of_mem h)

theorem xp : x ≠ p := fun e => f.dx.2 _ f.label (mem_insert.mpr (.inl e))

theorem zp : z ≠ p := fun e => f.dz.2 _ f.label (mem_insert.mpr (.inl e))

theorem ab_adj : J.Adj a b := f.clique _ (by simp) _ (by simp) f.ab

theorem ac_adj : J.Adj a c := f.clique _ (by simp) _ (by simp) f.ac

theorem no_yz : ¬ J.Adj y z := by
  intro hit
  have m : z ∈ anchors J S y := mem_anchors.mpr ⟨f.old.hy,hit⟩
  rw [f.mate,mem_insert,mem_insert] at m
  exact m.elim f.old.ne.symm fun h => h.elim (f.low_ne (by simp : c ∈ ({a,b,c} : Finset V)) f.dz.1).symm f.z_out

theorem a_low : a ∈ lowPart J 4 S := f.low (by simp)
theorem c_low : c ∈ lowPart J 4 S := f.low (by simp)

theorem a_contacts (hi : HighAt J S i) (ip : i ≠ p) (ia : J.Adj i a) :
    anchors J S a = {p,b,c,i} := by
  have pb := f.swap.pa
  have pc : p ≠ c := by
    intro eq
    exact f.fresh.missing (eq.symm ▸ f.yc.symm)
  symm
  apply eq_of_subset_of_card_le (insert_subset (mem_anchors.mpr ⟨f.fresh.hx,f.pa.symm⟩)
    (insert_subset (mem_anchors.mpr ⟨(mem_filter.mp f.swap.a_low).1,f.ab_adj⟩)
      (insert_subset (mem_anchors.mpr ⟨(mem_filter.mp f.c_low).1,f.ac_adj⟩)
        (singleton_subset_iff.mpr (mem_anchors.mpr ⟨hi.1,ia.symm⟩)))))
  rw [card_eq_four.mpr ⟨_,_,_,_,pb.ne,pc,ip.symm,f.bc,f.low_ne (by simp) hi,
    f.low_ne (by simp) hi,rfl⟩]
  exact (mem_filter.mp f.a_low).2.le

theorem c_contacts (hi : HighAt J S i) (iy : i ≠ y) (ic : J.Adj i c) :
    anchors J S c = {y,a,b,i} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset (mem_anchors.mpr ⟨f.fresh.hy,f.yc.symm⟩)
    (insert_subset (mem_anchors.mpr ⟨(mem_filter.mp f.a_low).1,f.ac_adj.symm⟩)
      (insert_subset (mem_anchors.mpr ⟨(mem_filter.mp f.swap.a_low).1,f.swap.ac_adj.symm⟩)
        (singleton_subset_iff.mpr (mem_anchors.mpr ⟨hi.1,ic.symm⟩)))))
  rw [card_eq_four.mpr ⟨_,_,_,_,(f.low_ne (by simp) f.dy.1).symm,
    (f.low_ne (by simp) f.dy.1).symm,iy.symm,f.ab,f.low_ne (by simp) hi,
    f.low_ne (by simp) hi,rfl⟩]
  exact (mem_filter.mp f.c_low).2.le

theorem z_case (za : J.Adj z a) :
    (J.Adj x c ∧ J.Adj z b) ∨ (J.Adj x b ∧ J.Adj z c) := by
  rcases f.table with ⟨xc,_,zb⟩ | ⟨xa,_⟩ | ⟨xb,zc,_⟩
  · exact .inl ⟨xc,zb⟩
  · have hit : z ∈ anchors J S a := mem_anchors.mpr ⟨f.old.hy,za.symm⟩
    rw [f.a_contacts f.dx.1 f.xp xa,mem_insert,mem_insert,mem_insert,mem_singleton] at hit
    exact (hit.elim f.zp fun g => g.elim f.swap.right_ne.symm fun k =>
      k.elim (f.low_ne (by simp : c ∈ ({a,b,c} : Finset V)) f.dz.1).symm f.old.ne.symm).elim
  · exact .inr ⟨xb,zc⟩

theorem x_case (xc : J.Adj x c) : J.Adj z a ∧ J.Adj z b := by
  have no : ¬ J.Adj z c := by
    intro e
    have hit : z ∈ anchors J S c := mem_anchors.mpr ⟨f.old.hy,e.symm⟩
    rw [f.c_contacts f.dx.1 f.left.ne xc,mem_insert,mem_insert,mem_insert,mem_singleton] at hit
    exact hit.elim f.right.symm fun g => g.elim f.right_ne.symm fun k =>
      k.elim f.swap.right_ne.symm f.old.ne.symm
  rcases f.table with ⟨_,za,zb⟩ | ⟨_,_,zc⟩ | ⟨_,zc,_⟩
  · exact ⟨za,zb⟩
  · exact (no zc).elim
  · exact (no zc).elim

theorem z_contacts (us : u ∈ S) (zu : J.Adj z u) : u ∈ U ∨ u ∈ ({a,b,c} : Finset V) := by
  have hit : u ∈ anchors J S z := mem_anchors.mpr ⟨us,zu⟩
  have part {i j} (hi : i ∈ ({a,b,c} : Finset V)) (hj : j ∈ ({a,b,c} : Finset V))
      (ij : i ≠ j) (zi : J.Adj z i) (zj : J.Adj z j) : u ∈ U ∨ u ∈ ({a,b,c} : Finset V) := by
    have eq := high_contacts_eq f.dz.1 f.old.size
      (fun _ h => ⟨(mem_filter.mp (f.old.low h)).1,f.old.second _ h⟩) zi zj
      (mem_filter.mp (f.low hi)).1 (mem_filter.mp (f.low hj)).1
      (f.unmarked _ hi).2 (f.unmarked _ hj).2 ij
    rw [eq,mem_insert,mem_insert] at hit
    rcases hit with rfl | rfl | m
    · exact .inr hi
    · exact .inr hj
    · exact .inl m
  rcases f.table with ⟨_,za,zb⟩ | ⟨_,zb,zc⟩ | ⟨_,zc,za⟩
  · exact part (by simp) (by simp) f.ab za zb
  · exact part (by simp) (by simp) f.bc zb zc
  · exact part (by simp) (by simp) f.ac.symm zc za

end BK9.V3.MarkedLayout
