import ThreeTipsTwin
import Partition.ActualRows

/-! A353 v2 VIII §4. A recorded completion on a six cannot enter H.
This uses the actual terminal system before any reference maximum. -/

namespace BK9.V3.Partition
open Finset Static Inactive Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R X : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}
  {l k : Lift V} {I : Finset V} {r : Position V}

theorem Wide.on_sole (s : Wide G p q x y r) (m : Reverse.Minimum G)
    (on : ¬ Off q.right x) : Sole G (anchors G q.B x) x := by
  cases s.use with
  | ordinary d => exact (on d.off).elim
  | large c xx => exact (on ((c.large xx).off m (s.source.stable m).right)).elim
  | paired _ _ one => exact one
  | two c => exact ⟨c.double.wr,fun _ h => c.double.unique_left m h⟩

/-- The recorded vertex is retained by B whenever the label survives. -/
theorem Tied.record_on_B (t : Tied G p q) (m : Reverse.Minimum G)
    (lab : q.right i = some (R,z)) : z ∈ q.B := by
  have g := t.stable m
  have c := g.right.label _ _ _ lab
  exact (t.filled z).resolve_right fun hz =>
    g.primary.right _ (insert_subset hz c.sub) (c.four.insert c.record)

theorem Stage.fixed_by_six (g : Stage G p D l) (m : Reverse.Minimum G)
    (lab : l.state.right i = some (R,z)) (f : FourIndex G l I) (zi : z ∈ l.rows I)
    (size : X.card = 6) (sup : support G (l.rows I) = (X : Set V))
    (path : ReflTransGen (Transit G p D) l k) :
    k.state.right i = some (R,z) := by
  induction path with
  | refl => exact lab
  | @tail h k path step ih =>
    obtain ⟨a,b,act,_⟩ := step
    have s := act.wide m
    have t := act.source
    have c := (t.stable m).right.label _ _ _ ih
    have atH := (f.walk m path).1
    have zh : z ∈ h.rows I := by
      rw [g.index_rows m f path]
      exact mem_inter.mpr ⟨actualRows_in (p := p) (D := D) (G := G) .refl I zi,
        t.record_on_B m ih⟩
    have out : a ∉ R := by
      intro ar
      have sole := s.on_sole m (fun off => off _ _ _ ih ar)
      have eff := s.effect m
      have eq := (t.stable m).primary.flip.opp_coincide m.degree_le eff.own eff.saves
        atH.sub atH.four zh (c.record _ ar).symm
      have one : Sole G (h.rows I) a := by rw [eq];exact sole
      have key : insert a (h.rows I) = X :=
        Finset.coe_injective (one.support_eq.symm.trans ((g.support_eq m f path).trans sup))
      have le := card_insert_le a (h.rows I)
      rw [key,size,atH.four.card_eq] at le
      omega
    rw [s.book_right]
    simp [revise,ih,out]

theorem EdgeTwin.stays (e : EdgeTwin G l.state x z) (m : Reverse.Minimum G)
    (g : Stage G p D l) (path : ReflTransGen (Transit G p D) l k) :
    z ∈ k.state.B := by
  obtain ⟨i,R,u,lab,d,_⟩ := e
  obtain ⟨I,eq⟩ := l.index (anchors G l.state.B x)
  have f : FourIndex G l I :=
    ⟨by rw [eq];exact filter_subset ..,by rw [eq];exact d.right⟩
  have label := g.fixed_by_six m lab f (by rw [eq]; exact d.wp) (d.six m).card_eq
    (by rw [eq];exact (d.supports m).2) path
  exact (g.reached m path).tied.record_on_B m label

end BK9.V3.Partition
