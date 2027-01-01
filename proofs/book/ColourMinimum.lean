import BlankCore
import HistoriesCarry
import Partition.TipReturn

/-! # A single blank with both sides colourable -/
namespace ThreeEdges.OneBlank
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static GallaiForest
open ThreeEdges.Support.Policy
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {X Y U D S W A B Q T : Finset V} {x y u v z : V}

structure Pair (G : SimpleGraph V) (X Y : Finset V) (x : V) : Prop where
  left : ColOn G X 4
  right : ColOn G Y 4
  off : x ∉ X
  out : x ∉ Y
  dis : Disjoint X Y
  cover : ∀ v, v = x ∨ v ∈ X ∨ v ∈ Y

structure Best (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (x : V) : Prop
    extends Pair G X Y x where
  least : ∀ A B v, Pair G A B v → edges G X + edges G Y ≤ edges G A + edges G B

theorem exists_best (m : Reverse.Minimum G) : ∃ X Y x, Best G X Y x := by
  obtain ⟨x,i⟩ := m.crit.nonempty
  obtain ⟨c,b,p⟩ := m.crit.2 x i
  let X := (univ.erase x).filter fun u => c u < 4
  let Y := (univ.erase x).filter fun u => ¬ c u < 4
  have pair : Pair G X Y x := by
    refine ⟨⟨c,fun _ k => (mem_filter.mp k).2,fun _ k _ l =>
      p _ (mem_filter.mp k).1 _ (mem_filter.mp l).1⟩,⟨fun v => c v - 4,?_,?_⟩,
      by simp [X],by simp [Y],disjoint_left.mpr fun _ k l =>
        (mem_filter.mp l).2 (mem_filter.mp k).2,?_⟩
    · intro v k
      have := b v (mem_filter.mp k).1
      dsimp only
      omega
    · intro v k u l e
      have := p v (mem_filter.mp k).1 u (mem_filter.mp l).1 e
      have := (mem_filter.mp k).2
      have := (mem_filter.mp l).2
      dsimp only
      omega
    intro v
    by_cases h : v = x
    · exact .inl h
    have k := mem_erase.mpr ⟨h,mem_univ v⟩
    exact .inr ((em (c v < 4)).imp (fun a => mem_filter.mpr ⟨k,a⟩)
      (fun a => mem_filter.mpr ⟨k,a⟩))
  let R := fun n => ∃ A B v, Pair G A B v ∧ edges G A + edges G B = n
  have ne : ∃ n, R n := ⟨_,_,_,_,pair,rfl⟩
  obtain ⟨A,B,v,h,k⟩ := Nat.find_spec ne
  exact ⟨A,B,v,h,fun D E z q => k.le.trans (Nat.find_min' ne ⟨D,E,z,q,rfl⟩)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Pair.flip (p : Pair G X Y x) : Pair G Y X x :=
  ⟨p.right,p.left,p.out,p.off,p.dis.symm,fun v => (p.cover v).imp_right Or.symm⟩

omit [Fintype V] [DecidableEq V] in
theorem Best.flip (p : Best G X Y x) : Best G Y X x :=
  ⟨p.toPair.flip,fun _ _ _ h => by simpa only [add_comm] using p.least _ _ _ h.flip⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Pair.turn (p : Pair G X Y x) (i : v ∈ places G (insert x X)) :
    Pair G ((insert x X).erase v) Y v := by
  obtain ⟨k,h⟩ := mem_filter.mp i
  have d := disjoint_insert_left.mpr ⟨p.out,p.dis⟩
  refine ⟨h,p.right,notMem_erase _ _,disjoint_left.mp d k,d.mono_left (erase_subset ..),?_⟩
  intro a
  by_cases t : a = v
  · exact .inl t
  rcases p.cover a with e | e | e
  · exact .inr (.inl (mem_erase.mpr ⟨t,mem_insert.mpr (.inl e)⟩))
  · exact .inr (.inl (mem_erase.mpr ⟨t,mem_insert_of_mem e⟩))
  exact .inr (.inr e)

omit [Fintype V] in
theorem Best.compare (p : Best G X Y x) (i : v ∈ places G (insert x X)) :
    degIn G (insert x X) v ≤ degIn G X x ∧
    (degIn G X x ≤ degIn G (insert x X) v → Best G ((insert x X).erase v) Y v) := by
  have pair := p.turn i
  have a := p.least _ _ _ pair
  have b := edges_insert (G := G) p.off
  have e := edges_erase (G := G) (mem_filter.mp i).1
  refine ⟨by omega,fun h => ⟨pair,fun _ _ _ q => ?_⟩⟩
  exact le_trans (by omega : _ ≤ edges G X + edges G Y) (p.least _ _ _ q)

theorem Pair.bad (p : Pair G X Y x) (m : Reverse.Minimum G) : ¬ ColOn G (insert x X) 4 :=
  fun h => m.not_colorable (Histories.combine (fun v => by
    rw [mem_insert,or_assoc]; exact p.cover v) h p.right)

omit [Fintype V] in
theorem add_four (col : ColOn G S 4) (few : degIn G S v < 4) : ColOn G (insert v S) 4 := by
  obtain ⟨c,h,p⟩ := col
  obtain ⟨a,i,k⟩ := exists_mem_notMem_of_card_lt_card
    (show ((anchors G S v).image c).card < (range 4).card by
      rw [card_range]; exact card_image_le.trans_lt few)
  have miss (z) (l : z ∈ S) (e : G.Adj v z) : c z ≠ a := fun t =>
    k (mem_image.mpr ⟨z,mem_anchors.mpr ⟨l,e⟩,t⟩)
  refine ⟨fun z => if z = v then a else c z,?_,?_⟩
  · intro z l
    dsimp only
    split
    · exact mem_range.mp i
    next n => exact h _ ((mem_insert.mp l).resolve_left n)
  intro u j w l e
  dsimp only
  split_ifs with r s t
  · exact False.elim (e.ne (r.trans s.symm))
  · subst u; exact (miss w ((mem_insert.mp l).resolve_left s) e).symm
  · subst w; exact miss u ((mem_insert.mp j).resolve_left r) e.symm
  exact p _ ((mem_insert.mp j).resolve_left r) _ ((mem_insert.mp l).resolve_left t) e

theorem Pair.four (p : Pair G X Y x) (m : Reverse.Minimum G) : 4 ≤ degIn G X x :=
  le_of_not_gt fun h => p.bad m (add_four p.left h)

theorem Pair.bound (p : Pair G X Y x) (m : Reverse.Minimum G) (v : V) :
    degIn G (insert x X) v + degIn G Y v ≤ 9 := by
  rw [← degIn_union (disjoint_insert_left.mpr ⟨p.out,p.dis⟩)]
  exact (degIn_mono (subset_univ _) _).trans (by rw [degIn_univ]; exact m.degree_le _)

theorem Best.cap (p : Best G X Y x) (m : Reverse.Minimum G) (k : v ∈ insert x X) :
    degIn G (insert x X) v ≤ 5 := by
  have t := p.bound m v
  by_contra n
  have few : degIn G Y v < 4 := by omega
  have d := disjoint_insert_left.mpr ⟨p.out,p.dis⟩
  have ny := disjoint_left.mp d k
  have col := add_four p.right few
  have vx : v ≠ x := by rintro rfl; exact p.flip.bad m col
  have i := (mem_insert.mp k).resolve_left vx
  have q : Pair G (X.erase v) (insert v Y) x := by
    refine ⟨p.left.mono (erase_subset ..),col,fun h => p.off (mem_of_mem_erase h),
      fun h => p.out ((mem_insert.mp h).resolve_left vx.symm),
      disjoint_insert_right.mpr ⟨notMem_erase _ _,p.dis.mono_left (erase_subset ..)⟩,?_⟩
    intro a
    have := p.cover a
    simp only [mem_erase,mem_insert]
    tauto
  have l := p.least _ _ _ q
  rw [edges_insert ny] at l
  have := edges_erase (G := G) i
  have r := K6Free.degIn_insert_of_notMem (G := G) (x := v) p.off
  split_ifs at r <;> omega

end ThreeEdges.OneBlank
