import Partition.SwapEffect

/-! # A353 v2 VI §3. Ordinary substitution is a three-step walk in Y -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q r : Position V} {H B R : Finset V}

omit [Fintype V] in
theorem Filled.swap (f : Filled B H) :
    Filled ((insert x B).erase y) (insert y (H.erase x)) := by
  intro v
  by_cases vy : v = y
  · exact .inr (mem_insert.mpr (.inl vy))
  by_cases vx : v = x
  · exact .inl (mem_erase.mpr ⟨vy,mem_insert.mpr (.inl vx)⟩)
  rcases f v with vb | vh
  · exact .inl (mem_erase.mpr ⟨vy,mem_insert_of_mem vb⟩)
  exact .inr (mem_insert_of_mem (mem_erase.mpr ⟨vx,vh⟩))

theorem OptionAt.small (o : OptionAt G p q x) (m : Reverse.Minimum G) (c : Chosen G p q) :
    ¬ Large G x := by
  obtain ⟨r,path,_,_,a⟩ := o
  exact ((c.reached path).stable m).small _ a.hole

theorem OptionAt.off (o : OptionAt G p q x) (m : Reverse.Minimum G) (c : Chosen G p q) :
    Off q.right x := by
  intro j R z lab h
  exact (o.data m c).2.1 j (actual_in c.flip.path lab h)

theorem Departure.substitute (d : Departure G q x) (m : Reverse.Minimum G)
    (c : Chosen G p q) (hit : y ∈ anchors G q.B x) (o : OptionAt G p q y) :
    ReflTransGen (Restricted G p) q (q.substitute x y) ∧ SwapEffect G q.H q.B x y := by
  obtain ⟨i,a⟩ := d.activation m c.toBest
  have up : ReflTransGen (Restricted G p) q (q.vacate x) := .single (d.delete m c.toBest)
  have step := a.exact_release m (c.reached up) hit (o.reached c up)
  obtain ⟨z,lab⟩ := a.label
  have next := a.released m hit step rfl rfl (by simp [revise,lab,hit])
  have atNext := c.reached (up.tail step)
  exact ⟨(up.tail step).tail (next.exact_fill m atNext),
    (c.stable m).primary.flip.swap_effect m d.own d.saves hit (next.free_other m atNext)⟩

theorem Departure.incoming (d : Departure G q x) (m : Reverse.Minimum G)
    (c : Chosen G p q) (hit : y ∈ anchors G q.B x) (o : OptionAt G p q y) :
    Departure G (q.substitute x y) y := by
  obtain ⟨up,e⟩ := d.substitute m c hit o
  have out := disjoint_left.mp (c.stable m).primary.disj (mem_anchors.mp hit).1
  refine ⟨mem_insert_self _ _,o.small m c,o.off m c,?_⟩
  change cost G (insert y (q.H.erase x)) = cost G ((insert y (q.H.erase x)).erase y) + 5
  rw [erase_insert (fun h => out (mem_erase.mp h).2),e.first,d.saves]

def Position.largeSwap (q : Position V) (x y : V) :=
  {q with B := (insert x q.B).erase y,H := insert y (q.H.erase x)}

theorem Best.large_exact (b : Best G p q) (m : Reverse.Minimum G) (own : x ∈ q.H)
    (large : Large G x) (saves : cost G q.H = cost G (q.H.erase x) + 5)
    (hit : y ∈ anchors G q.B x) : Restricted G p q (q.largeSwap x y) := by
  obtain ⟨r,step,left,right⟩ := b.flip.large_exchange m own large saves hit
  have move : Move G q.flip (q.largeSwap x y).flip :=
    (Local.large (p := q.flip) x y own large saves hit).move m (b.stable m).flip
  simpa using (step.replace move left right).flip

end BK9.V3.Partition
