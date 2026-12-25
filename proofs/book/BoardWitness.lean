import Simultaneous

/-! # The two choices and the return walk on the actual board -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

open Relation
variable {t : Sides V} {h : P.State G r K}


def Live (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) (x : V) :=
  Surviving J W x ∧ (∃ y, Surviving J W y ∧ J.Adj x y) ∧
    ¬ P.Reserved G s b J W (releaseGroup G (s b) x)

def Choices (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) (x : V) (T : Finset V) :=
  T.card = 2 ∧ ∀ z ∈ T, z ∈ fixed G s b ∧ z ∈ W ∧ J.Adj x z ∧ degIn J W z = 4 ∧
    ¬ Interior J W z

theorem sink_at (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t) : Sink (P.Move G r K b) t :=
  fun _ e => (sink _ (path.trans e)).trans path

namespace Layout.Report
variable {l : P.Layout G r K b h} (j : l.Report)
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) h.val)
include m sel sink

theorem choices (live : P.Live G j.pos.state.val b j.graph j.vertices x) :
    ∃ D T, l.board.active j D x ∧ Choices G j.pos.state.val b j.graph j.vertices x T ∧
      ∀ z ∈ T, l.board.Pick G D x z := by
  classical
  obtain ⟨sx,⟨y,sy,xy⟩,no⟩ := live
  obtain ⟨D,hd,hx,hy⟩ := j.pos.active_key sel m sink j.witness sx sy xy no
  have rd := j.pos.ready D hd
  obtain ⟨v,vf,w,wf,ne,xv,xw,vd,wd,lv,lw⟩ :=
    rd.qualifies m sel .refl (mem_union_left _ hx) (rd.here hx)
  have c := j.pos.state.property.1.1.1
  have sat := (j.witness.saturated (c b).1 (m.degree_le _) sx.1 sx.2.1).2.2.1
  have cap (u) (hu : u ∈ j.vertices) :=
    (card_le_card (j.witness.anchors_le u)).trans (j.witness.upper (c b).1 (m.degree_le _) hu)
  have keep := (survives j.witness.critical cap sx.1 sx.2.1 sx.2.2).2
  have data (z) (k : z ∈ ({v,w} : Finset V)) :
      z ∈ fixed G j.pos.state.val b ∧ G.Adj x z ∧ l.board.qualifies D z := by
    change _ ∧ _ ∧ z ∉ D ∧ degIn G (l.domain D) z ≤ (l.pool D).card + 1
    rw [← j.pos.span D hd,← j.pos.size hd]
    rcases mem_insert.mp k with rfl | e
    · exact ⟨vf,xv,vd,lv⟩
    rw [mem_singleton.mp e]
    exact ⟨wf,xw,wd,lw⟩
  have hit (z) (k : z ∈ ({v,w} : Finset V)) :=
    mem_anchors.mp (sat.ge (mem_anchors.mpr ⟨(mem_filter.mp (data z k).1).1,(data z k).2.1⟩))
  refine ⟨D,{v,w},⟨hd,hx,sx,y,hy,sy,xy⟩,⟨by simp [ne],?_⟩,?_⟩
  · intro z k
    obtain ⟨zw,e⟩ := hit z k
    exact ⟨(data z k).1,zw,e,(fixed_low m c j.witness zw (data z k).1).1,keep z e⟩
  intro z k
  obtain ⟨f,e,qual⟩ := data z k
  exact ⟨(boardFixed_eq m sel sink j.pos.path).le (boardFixed_mem m c j.witness (hit z k).1 f),qual,e⟩

theorem exchange_walk {L : Finset V} (active : l.board.active j D x)
    (slack : ∀ v ∈ j.vertices, Release G (j.pos.state.val b) v → v ∉ L →
      5 ≤ degIn G j.vertices v) :
    ∃ (p : ThreeEdges.Walk G (j.vertices.erase x) L x) (a : l.Place) (q : l.Position),
      l.board.group a = D ∧ l.board.spare q a = x ∧
      ∀ v ∈ l.board.member q (l.board.group a), v ∉ l.board.fixed ∧ p.trial v x := by
  classical
  obtain ⟨hd,hx,sx,y,hy,_,xy⟩ := active
  have rd := j.pos.ready D hd
  have many := one_lt_card.mpr ⟨x,hx,y,hy,xy.ne⟩
  have size := j.pos.size hd
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (l.pool D).card by omega)
  let a : l.Place := ⟨(D,z),hd,hz⟩
  have hw := j.pos.seat_mem a
  obtain ⟨move,_,p,test⟩ := rd.domain.depart m sel (sink_at sink j.pos.path)
    j.witness sx.1 sx.2.1 (.inl sx.2.2) (mem_union_left _ hx) (mem_union_left _ hy)
    (rd.here hy) xy.ne.symm (mem_union_right _ hw) (rd.away hw) slack
  obtain ⟨q,id,seat,_,_⟩ := j.pos.advance m sel sink a hx move
  refine ⟨p,a,q,rfl,seat,?_⟩
  intro v hv
  change v ∈ q.row D at hv
  have vs := (q.ready D hd).here hv
  have sub : v ∈ j.pos.row D ∪ j.pos.spares D := by
    rw [Position.row,Position.spares,j.pos.span D hd,← q.span D hd]
    exact mem_union_left _ hv
  refine ⟨fun f => (mem_sdiff.mp hv).2
    (boardFixed_sub ((boardFixed_eq m sel sink q.path).ge f)),test _ (mem_inter.mpr ⟨sub,?_⟩)⟩
  rw [← id]
  exact vs

#print axioms choices
#print axioms exchange_walk
end Layout.Report
end ThreeEdges.Support.Policy
