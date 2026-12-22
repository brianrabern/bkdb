import Partition.TipGeometry

/-! # A353 v2 V §3. Primary equality and exact tip degrees -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {H B W P : Finset V} {a b x p : V}

structure TipResult (G : SimpleGraph V) [DecidableRel G.Adj] (H B P : Finset V)
    (a b p : V) : Prop where
  primary : Primary G (insert p (H \ {a,b})) (receive B p a b)
  save : cost G (insert p (H \ {a,b})) + 4 = cost G H
  gain : cost G (receive B p a b) = cost G B + 4
  left : degIn G H a = 4
  right : degIn G H b = 4
  exitA : degIn G (B \ P) a = 1
  exitB : degIn G (B \ P) b = 1
  uncounted : ∀ C ∈ counted G B, ∀ u ∈ C, u ∉ P → ¬ G.Adj a u ∧ ¬ G.Adj b u

theorem TipSide.compare (s : TipSide G B P a b) (h : Primary G H B) (fill : Filled H B)
    (hp : p ∈ P) (free : Free G (insert p (H \ {a,b})))
    (saving : cost G (insert p (H \ {a,b})) + 4 ≤ cost G H)
    (la : 4 ≤ degIn G H a) (lb : 4 ≤ degIn G H b)
    (ca : degIn G H a + degIn G (B \ P) a ≤ 5)
    (cb : degIn G H b + degIn G (B \ P) b ≤ 5) :
    TipResult G H B P a b p := by
  have next : Valid G (insert p (H \ {a,b})) (receive B p a b) :=
    ⟨s.separate hp h.disj,free,s.free hp h.right (by omega) (by omega)⟩
  have after := fill.send_tips (a := a) (b := b) (p := p)
  have low := h.optimal _ _ next
  unfold total at low
  rw [fill.empty,after.empty,card_empty] at low
  have countedBound := card_le_card (s.survives hp)
  have countEq := card_erase_add_one s.whole
  have gain : cost G (receive B p a b) + (counted G B).card =
      cost G B + 3 + degIn G (B \ P) a + degIn G (B \ P) b + (counted G (receive B p a b)).card := by
    unfold cost
    rw [s.edge_change hp]
    omega
  refine ⟨h.move next ?_,by omega,by omega,by omega,by omega,by omega,by omega,
    fun _ hc _ hu out => s.uncounted hp (by omega) hc hu out⟩
  unfold total
  rw [after.empty,fill.empty,card_empty]
  omega

/-- The comparison neither assumes nor uses that the tips are off the labels. -/
theorem Witness.compare_tips (w : Witness G H J W) (h : Primary G H B) (fill : Filled H B)
    (m : Reverse.Minimum G) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (d : TwoTips G (anchors G B x) x a b) (hp : p ∈ anchors G B x)
    (safe : ∀ u ∈ Tips.exterior (insert x (anchors G B x)) a b, G.Adj x u → ¬ G.Adj p u) :
    TipResult G H B (anchors G B x) a b p ∧
    a ∈ W ∧ b ∈ W ∧ degIn J W a = 4 ∧ degIn J W b = 4 := by
  have side := w.tip_side h fill m hx high d
  have ha := w.tip_inside h fill (m.degree_le _) hx high d.left d.ax
  have hb := w.tip_inside h fill (m.degree_le _) hx high d.right d.bx
  obtain ⟨la,ja,ca⟩ := w.tip_degrees h (m.degree_le _) ha side.sub d.four d.left
  obtain ⟨lb,jb,cb⟩ := w.tip_degrees h (m.degree_le _) hb side.sub d.four d.right
  obtain ⟨ret,free⟩ := d.returning m (h.disj.mono_right side.sub) h.left hp safe
  have xt : x ∈ W \ {a,b} :=
    mem_sdiff.mpr ⟨hx,by simp [d.ax.ne.symm,d.bx.ne.symm]⟩
  have saving := w.tip_saving h.left ha hb side.diff side.miss (by omega) (by omega)
    xt (d.xp _ hp).symm (disjoint_right.mp h.disj (side.sub hp)) ret
  have result := side.compare h fill hp free saving (la.trans ja) (lb.trans jb) ca cb
  rw [result.left] at ja
  rw [result.right] at jb
  exact ⟨result,ha,hb,le_antisymm ja la,le_antisymm jb lb⟩

theorem High.compare_tips (high : High G H x) (h : Primary G H B) (fill : Filled H B)
    (m : Reverse.Minimum G) (d : TwoTips G (anchors G B x) x a b) :
    ∃ p ∈ anchors G B x, TipResult G H B (anchors G B x) a b p := by
  obtain ⟨J,W,w,hx,dJ,mem⟩ := high
  obtain ⟨p,hp,safe⟩ := d.choose m
  exact ⟨p,hp,(w.compare_tips h fill m hx mem d hp safe).1⟩

end BK9.V3.Partition
