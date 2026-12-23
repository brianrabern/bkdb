import Partition.Ties

/-! # A353 v2 VI §4. Preservation of both ties under ordinary and protected swaps -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q r : Position V} {R : Finset V}

def MissingTip (G : SimpleGraph V) (x : V) : Prop :=
  ∃ K y, K.card = 6 ∧ Tips.Display G K x y

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem display_symm (h : Tips.Display G R x y) : Tips.Display G R y x :=
  ⟨h.clique,h.size,h.ne.symm,fun e => h.nonedge e.symm,h.right,h.left⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem MissingTip.large (h : MissingTip G x) : Large G x := by
  obtain ⟨K,y,size,d⟩ := h
  have six : G.IsNClique 6 K := ⟨fun _ i _ j => d.clique _ i _ j,size⟩
  exact ⟨_,six.insert d.left,mem_insert_self _ _⟩

omit [DecidableRel G.Adj] in
theorem together_swap (left : r.B = (insert x q.B).erase y)
    (right : r.H = insert y (q.H.erase x)) (nx : ¬ MissingTip G x) (ny : ¬ MissingTip G y) :
    together G r = together G q := by
  ext ⟨K,u,v⟩
  rw [mem_together,mem_together]
  refine and_congr_right fun size => and_congr_right fun d => ?_
  have a : MissingTip G u := ⟨K,v,size,d⟩
  have b : MissingTip G v := ⟨K,u,size,display_symm d⟩
  have ux : u ≠ x := fun e => nx (e ▸ a)
  have uy : u ≠ y := fun e => ny (e ▸ a)
  have vx : v ≠ x := fun e => nx (e ▸ b)
  have vy : v ≠ y := fun e => ny (e ▸ b)
  simp [left,right,ux,uy,vx,vy]

theorem SwapEffect.count (e : SwapEffect G q.H q.B x y)
    (left : r.B = (insert x q.B).erase y) (right : r.H = insert y (q.H.erase x)) :
    componentCount G r = componentCount G q := by
  rw [componentCount,componentCount,left,right,e.same,e.number]

theorem Tied.swap (t : Tied G p q) (up : ReflTransGen (Restricted G p) q r)
    (e : SwapEffect G q.H q.B x y) (left : r.B = (insert x q.B).erase y)
    (right : r.H = insert y (q.H.erase x)) (nx : ¬ MissingTip G x) (ny : ¬ MissingTip G y) :
    Tied G p r :=
  t.reached up (by rw [left,right]; exact t.filled.swap) (e.count left right)
    (together_swap left right nx ny)

theorem Departure.tied (d : Departure G q x) (m : Reverse.Minimum G) (t : Tied G p q)
    (hit : y ∈ anchors G q.B x) (o : OptionAt G p q y) : Tied G p (q.substitute x y) := by
  obtain ⟨up,e⟩ := d.substitute m t.toChosen hit o
  exact t.swap up e rfl rfl (fun tip => d.small tip.large)
    (fun tip => o.small m t.toChosen tip.large)

theorem Protected.tied (a : Protected G q i x R) (m : Reverse.Minimum G) (t : Tied G p q)
    (hit : Completes G R y) (step : Restricted G p q (q.exchange x y)) :
    Tied G p (q.exchange x y) := by
  have pair := a.paired m (t.stable m).toGood hit
  have effect := a.effect m (t.stable m).toGood hit
  have sy : ¬ Large G y := fun h => pair.small
    (h.five m (pair.left.insert hit) (mem_insert_self _ _) (mem_insert_of_mem a.xr))
  have tied := t.flip.swap (.single step.flip) effect rfl rfl (fun h => pair.small h.large)
    (fun h => sy h.large)
  simpa using tied.flip

theorem Tied.large (t : Tied G p q) (m : Reverse.Minimum G) (own : x ∈ q.H)
    (large : Large G x) (saves : cost G q.H = cost G (q.H.erase x) + 5)
    (hit : y ∈ anchors G q.B x) (nx : ¬ MissingTip G x) (ny : ¬ MissingTip G y) :
    Tied G p (q.largeSwap x y) :=
  t.swap (.single (t.toBest.large_exact m own large saves hit))
    ((t.stable m).primary.flip.large_effect m own large saves hit) rfl rfl nx ny

end BK9.V3.Partition
