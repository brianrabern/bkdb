import TreeBarrier

/-! # A move preserves every other release -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

namespace Departure
variable (d : P.Departure G r K s b x w J W) (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (next : (P.chosen G r).current K (exchange s b x w))

include d in
theorem outside : w ∉ s b :=
  Finset.disjoint_right.mp (d.cur.1.1.1 b).1.disj (mem_anchors.mp d.hit).1

include d m next in
theorem enters :
    Release G (exchange s b x w b) w ∧
      anchors G (exchange s b x w (!b)) w = (insert x (anchors G (s (!b)) x)).erase w :=
  return_release m d.cur.1.1.1 (d.source m) d.hit
    ((d.cur.1.1.1.swap_iff m.degree_le (d.source m) d.hit).mp next.1.1.1)

include d m sel next

/-- If the entrant belongs to the obstructing tree, its root four
rules out a deletion within the same group. Outside the group the
entrant has five neighbours left, so there are two disjoint branches. -/
private theorem no_root (rv : Release G (s b) v) (ne : v ≠ x)
    (c : C ∈ counted G ((exchange s b x w b).erase v)) (wc : w ∈ C) : False := by
  let X := (s b).erase x
  let T := X.erase v
  have vx : v ∈ X := mem_erase.mpr ⟨ne,rv.1⟩
  have out : w ∉ X := fun h => d.outside (mem_of_mem_erase h)
  have diff : w ≠ v := fun e => d.outside (e.symm ▸ rv.1)
  have eq : exchange s b x w b = insert w X := by simp [exchange,X]
  have p := (next.1.1.1 b).1
  obtain ⟨rw,supp⟩ := d.enters m next
  have miss : ¬ G.Adj w v := by
    intro adj
    obtain ⟨sub,t,_⟩ := mem_counted.mp c
    obtain ⟨A,f,wa⟩ := tree_face t wc
    have vs : v ∈ exchange s b x w b := eq.symm ▸ mem_insert_of_mem vx
    have cv : Completes G (anchors G (exchange s b x w (!b)) w) v := by
      rw [supp]
      have xv := (d.meets m sel rv ne).mpr adj
      have same := sel.separated.common s d.cur b x v (d.source m) rv xv
      intro z hz
      rcases mem_insert.mp (mem_of_mem_erase hz) with rfl | h
      · exact xv.symm
      exact (mem_anchors.mp (same.le h)).2
    have off := d.movable.back m d.cur.1.1 next.1.1 (d.source m) d.hit
    have va := through_movable m next.1.1.1 (sel.backed.transfer sel.best next.1.1) rw off vs cv
      (R := A) ⟨f.sub.trans (sub.trans (erase_subset ..)),f.four,f.extendsTo⟩ wa
    exact notMem_erase v _ (sub (f.sub va))
  have five := (p.opposite (m.degree_le _) rw.1 rw.2).1
  rw [eq,add_degree out] at five
  have deg : degIn G T w = 5 := by
    have e := add_degree (J := G) (x := w) (notMem_erase v X)
    rw [insert_erase vx,ite_eq_right miss] at e
    simp at five
    exact e.symm.trans five
  rw [eq,erase_insert_of_ne diff] at c
  obtain ⟨A,ha,B,hb,diffAB,⟨a,aa,ea⟩,⟨z,zb,ez⟩⟩ :=
    two_branches c wc (fun h => out (mem_of_mem_erase h)) deg
  have all (D) (hd : D ∈ counted G T) (y) (hy : y ∈ D) (e : G.Adj w y) :
      (W.erase x).erase v ⊆ D := by
    have h : D ∈ counted G (((exchange s b x w b).erase v).erase w) := by
      rw [eq,erase_insert_of_ne diff,erase_insert (show w ∉ T from fun h => out (mem_of_mem_erase h))]
      exact hd
    obtain ⟨k,hk,vk⟩ := also_touches m p rw h hy e
    obtain ⟨l,hl,xl⟩ := also_touches m (d.cur.1.1.1 b).1 rv hd hk vk
    exact (d.covers m sel rv ne hd hl xl).2
  have ax := all _ ha _ aa ea
  have bx := all _ hb _ zb ez
  have size := d.witness.large (d.cur.1.1.1 b).1.left
  have num := card_erase_add_one d.mem
  have lo := card_le_card (show W.erase x ⊆ insert v ((W.erase x).erase v) from
    fun u h => mem_insert.mpr (or_iff_not_imp_left.mpr fun n => mem_erase.mpr ⟨n,h⟩))
  have := card_insert_le v ((W.erase x).erase v)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < ((W.erase x).erase v).card by omega)
  exact diffAB (counted_unique ha hb (ax ht) (bx ht))

theorem persists (rv : Release G (s b) v) (ne : v ≠ x) :
    Release G (exchange s b x w b) v := by
  have p := (d.cur.1.1.1 b).1
  have new : v ∈ exchange s b x w b := by simp [exchange,ne,rv.1]
  have five : degIn G (exchange s b x w b) v = 5 := by
    have eq := add_degree (J := G) (x := v) (notMem_erase x (s b))
    rw [insert_erase (d.source m).1] at eq
    have adj : G.Adj v w ↔ G.Adj v x := by
      rw [adj_comm,← d.meets m sel rv ne,adj_comm]
    simp only [exchange,↓reduceIte]
    simp only [add_degree (show w ∉ (s b).erase x from fun h => d.outside (mem_of_mem_erase h)),
      adj]
    rw [← eq]
    exact (p.opposite (m.degree_le _) rv.1 rv.2).1
  by_contra lost
  obtain ⟨C,c,u,uc,vu⟩ := blocked_tree (next.1.1.1 b).1 new five lost
  have out : w ∉ C := fun h => d.no_root m sel next rv ne c h
  have diff : w ≠ v := fun e => d.outside (e.symm ▸ rv.1)
  simp only [exchange,↓reduceIte,erase_insert_of_ne diff] at c
  obtain ⟨sub,t,cl⟩ := mem_counted.mp c
  have old : C ∈ counted G (((s b).erase x).erase v) :=
    mem_counted.mpr ⟨fun _ h => (mem_insert.mp (sub h)).resolve_left (fun e => out (e ▸ h)),t,
      fun _ h _ k => cl _ h _ (mem_insert_of_mem k)⟩
  obtain ⟨z,hz,xz⟩ := also_touches m p rv old uc vu
  obtain ⟨y,hy,wy⟩ := d.seen m sel rv ne old hz xz
  exact out (cl y hy w (mem_insert_self ..) wy.symm)

#print axioms persists
end Departure
end ThreeEdges.Support.Policy
