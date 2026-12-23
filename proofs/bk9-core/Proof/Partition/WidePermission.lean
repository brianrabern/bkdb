import Partition.StageLinked

/-! # A353 v2 VII §3. Every exchanged occupant passes the permission test -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q r : Position V} {x y : V} {X Q : Finset V}

theorem CompleteClass.permitted (c : CompleteClass G X) (m : Reverse.Minimum G)
    (sub : Q ⊆ X) (five : G.IsNClique 5 Q) (hit : y ∈ Q) : Permitted G Q y := by
  intro w out see
  have four : G.IsNClique 4 (Q.erase y) := five.erase_of_mem hit
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (Q.erase y).card by rw [four.card_eq]; decide)
  have vx := sub (mem_erase.mp hv).2
  have inc := large_five_inside m c.piece (c.large vx) (four.insert see)
    (mem_insert_of_mem hv) vx
  exact c.clique (inc (mem_insert_self _ _)) (sub hit) (fun h => out (h.symm ▸ hit))

theorem Wide.permission (a : Wide G p q x y r) (m : Reverse.Minimum G) :
    Permitted G (insert x (anchors G q.B x)) y := by
  have t := a.source
  have g := t.stable m
  cases a.use with
  | ordinary d hit o =>
    obtain ⟨i,act⟩ := d.activation m t.toBest
    have up : Relation.ReflTransGen (Restricted G p) q (q.vacate x) :=
      .single (d.delete m t.toBest)
    exact act.option_permission m (t.toChosen.reached up) hit (o.reached t.toChosen up)
  | large c xx own saves hit =>
    have sub := g.primary.flip.large_inside m own (c.large xx) saves c.piece xx
    exact c.permitted m (insert_subset xx sub)
      ((a.four m).insert fun _ h => (mem_anchors.mp h).2) (mem_insert_of_mem hit)
  | paired act only => exact (act.swap m g.flip.toGood only.1).reverse
  | two d => exact (d.active.swap m g.flip.toGood d.double.xp).reverse

theorem Wide.four_eq (a : Wide G p q x y r) (m : Reverse.Minimum G)
    (sub : Q ⊆ q.B) (four : G.IsNClique 4 Q) (hit : ¬ Disjoint Q (anchors G q.B x)) :
    Q = anchors G q.B x := by
  obtain ⟨v,hv,mem⟩ := not_disjoint_iff.mp hit
  have e := a.effect m
  exact (a.source.stable m).primary.flip.opp_coincide m.degree_le e.own e.saves sub four hv
    (mem_anchors.mp mem).2

theorem Wide.shrink (a : Wide G p q x y r) (m : Reverse.Minimum G) :
    support G ((insert x (anchors G q.B x)).erase y) ⊆ support G (anchors G q.B x) := by
  intro w hw
  have five := (a.four m).insert fun _ hv => (mem_anchors.mp hv).2
  have step := (a.permission m).shrink (x := x) five hw
  rw [erase_insert (show x ∉ anchors G q.B x from fun h => (mem_anchors.mp h).2.ne rfl)] at step
  exact step

end BK9.V3.Partition
