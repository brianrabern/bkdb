import Partition.ProtectedIndex

/-! # A353 v2 VII §3. The fixed wings and the two present central occupants -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D I A K R : Finset V}
  {l k : Lift V} {x y i z : V}

theorem Bond.central (b : Bond G l I i A K) (g : Good G l.state)
    (lab : l.state.right i = some (R,z)) :
    l.rows I ∩ (A ∩ K) = K \ R ∧ K \ A ⊆ R ∧ A \ K ⊆ l.rows I := by
  obtain ⟨T,w,old,eq⟩ := b.right
  rw [lab] at old
  cases old
  have label := g.right.label _ _ _ lab
  have sub : l.rows I ⊆ A := (occupants _).trans b.left.le
  have inc : R ⊆ K := (occupants _).trans eq.le
  have dis := g.primary.disj.mono b.node.sub label.sub
  have cover := b.cover g lab
  refine ⟨?_,?_,?_⟩
  · ext v
    constructor
    · intro h
      obtain ⟨vi,vak⟩ := mem_inter.mp h
      exact mem_sdiff.mpr ⟨(mem_inter.mp vak).2,disjoint_left.mp dis vi⟩
    intro h
    obtain ⟨vk,out⟩ := mem_sdiff.mp h
    have mem := mem_union_right A vk
    rw [← cover] at mem
    have vi := (mem_union.mp mem).resolve_right out
    exact mem_inter.mpr ⟨vi,mem_inter.mpr ⟨sub vi,vk⟩⟩
  · intro v hv
    obtain ⟨vk,out⟩ := mem_sdiff.mp hv
    have mem := mem_union_right A vk
    rw [← cover] at mem
    exact (mem_union.mp mem).resolve_left (fun h => out (sub h))
  intro v hv
  obtain ⟨va,out⟩ := mem_sdiff.mp hv
  have mem := mem_union_left K va
  rw [← cover] at mem
  exact (mem_union.mp mem).resolve_right (fun h => out (inc h))

theorem Bond.count (b : Bond G l I i A K) (g : Good G l.state) :
    (l.rows I ∩ (A ∩ K)).card + 4 = K.card := by
  obtain ⟨R,z,lab,eq⟩ := b.right
  have inc : R ⊆ K := (occupants _).trans eq.le
  rw [(b.central g lab).1,← (g.right.label _ _ _ lab).four.card_eq]
  exact card_sdiff_add_card_eq_card inc

theorem CaseTwo.central (c : CaseTwo G l.state.flip i x y z R) (m : Reverse.Minimum G)
    (g : Stage G p D l) (eq : l.rows I = anchors G l.state.B x)
    (walk : ReflTransGen (Transit G p D) l k) :
    (k.rows I ∩ {x,y,z}).card = 2 := by
  have good := (g.tied.stable m).toGood
  have b := c.bond m good eq
  have n := (b.reached m g walk).count ((g.reached m walk).tied.stable m).toGood
  have hit := c.active.opposite good.flip c.double.sp
  have key := c.double.inter
  rw [ite_eq_left hit] at key
  change insert x (anchors G l.state.B x) ∩ insert z (insert y R) = {x,y,z} at key
  rw [eq,key,(c.double.six m).card_eq] at n
  omega

/-- H label status is independent of the visit even for a vertex which
has left and returned between the visits. -/
theorem Stage.off_H (g : Stage G p D l) (m : Reverse.Minimum G)
    (walk : ReflTransGen (Transit G p D) l k)
    (own : x ∈ l.state.H) (off : Off l.state.right x) : Off k.state.right x := by
  intro j Q u lab hit
  have t := (g.reached m walk).tied.flip
  exact g.tied.flip.first.toStable.no_actual m g.tied.flip.path own off j
    (actual_in t.path lab hit)

end BK9.V3.Partition
