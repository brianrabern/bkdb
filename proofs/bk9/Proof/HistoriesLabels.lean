import HistoriesThree
import Partition.Representative

/-! VIII §3. Two new H positions that were adjacent on reference B
cannot include a protected H occupant. On returning, that occupant
must initiate at a locked index with room for just one H position. -/

namespace BK9.V3.Histories
open Finset Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] {D I W N : Finset V} {p : Position V}
  {L K : Lift V} {x y v : V}

theorem adjacent_new_off (m : Reverse.Minimum G) (g : BK9.V3.Partition.Stage G p D L)
    (path : ReflTransGen (Transit G p D) L K)
    (xb : x ∈ L.state.B) (yb : y ∈ L.state.B) (xh : x ∈ K.state.H) (yh : y ∈ K.state.H)
    (edge : G.Adj x y) : Off K.state.right x := by
  by_contra on
  have t := g.reached m path
  have dis := (t.tied.stable m).primary.disj
  obtain ⟨R,walk,z,r,a⟩ := departure_on_path m (g.terminal _ path)
    (disjoint_right.mp dis xh) xb
  have here := t.reached m walk
  have w := a.wide m
  have on' : ¬ Off R.state.right x :=
    fun h => on (here.off_H m (t.terminal _ walk) (w.effect m).own h)
  obtain ⟨I,f,eq,_⟩ := a.index (l := R) m
  obtain ⟨i,A,B,bond⟩ := w.bond m eq on'
  have cur := bond.reached m here (t.terminal _ walk)
  have ref := (f.walk m (g.terminal _ (path.trans walk))).1
  have xi : x ∈ L.rows I := by
    have mem := a.departure_row m eq
    rw [← g.actualRows_eq (path.trans walk) I] at mem
    exact g.occupant m ref mem xb
  have yi := g.mobile_full m ref xi ⟨K,path,xh⟩ yb edge
  have refsub : L.rows I ⊆ A := by
    intro u hu
    have mem : u ∈ actualRows G p D K I := actualRows_in (g.terminal _ path) I hu
    exact cur.left.le (cur.node.support m mem)
  have sub : insert x (insert y (K.rows I)) ⊆ A :=
    insert_subset (refsub xi) (insert_subset (refsub yi) (fun _ hu => cur.left.le (.inl hu)))
  have out : x ∉ K.rows I := fun h => disjoint_right.mp dis xh (cur.node.sub h)
  have out' : y ∉ K.rows I := fun h => disjoint_right.mp dis yh (cur.node.sub h)
  have bound := card_le_card sub
  rw [card_insert_of_notMem (by simp [edge.ne,out]),card_insert_of_notMem out',
    cur.node.four.card_eq,cur.five.card_eq] at bound
  omega

theorem new_label_limit (m : Reverse.Minimum G) (g : BK9.V3.Partition.Stage G p D L)
    (path : ReflTransGen (Transit G p D) L K)
    (new : ∀ u ∈ N, u ∈ L.state.B ∧ u ∈ K.state.H)
    (i R z) (lab : K.state.right i = some (R,z)) : (N ∩ R).card ≤ 1 := by
  have four := ((g.reached m path).tied.stable m).right.label _ _ _ lab
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xn,xr⟩ := mem_inter.mp hx
  obtain ⟨yn,yr⟩ := mem_inter.mp hy
  by_contra ne
  exact adjacent_new_off m g path (new x xn).1 (new y yn).1 (new x xn).2 (new y yn).2
    (four.four.isClique xr yr ne) i R z lab xr

theorem three_external (m : Reverse.Minimum G) (j : Joint G p D L K)
    (w : Witness G (K.state.H \ D) M W) (hv : v ∈ W)
    (three : N.card = 3) (ext : ∀ u ∈ N, External G p D L K v u) :
    v ∈ L.state.H ∧ (cyclicRows G K.state.H v).card = 4 ∧ Off K.state.right v ∧
      ∃ y z, y ≠ z ∧ Missing G p D L K v y ∧ Missing G p D L K v z :=
  three_missing m j w hv three ext fun i R z lab _ =>
    new_label_limit m j.base j.path (fun u hu => ⟨(ext u hu).old,(ext u hu).now⟩) i R z lab

end BK9.V3.Histories
