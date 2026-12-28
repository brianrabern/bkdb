import Simultaneous

/-! # The two choices and the return walk with a single reverse trial -/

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
  HighAt J W x ∧ (∃ y, HighAt J W y ∧ J.Adj x y) ∧
    ¬ P.Reserved G s b J W (releaseGroup G (s b) x)

def Choices (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) (x : V) (T : Finset V) :=
  T.card = 2 ∧ ∀ z ∈ T, z ∈ fixed G s b ∧ z ∈ W ∧ J.Adj x z ∧ degIn J W z = 4

theorem sink_at (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t) : Sink (P.Move G r K b) t :=
  fun _ e => (sink _ (path.trans e)).trans path

namespace Report
variable (j : Report h b)
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) h.val)
    {p : Board.Bans (Finset V) V}
include m sel sink

theorem choices (ok : (board h b).Keeps p j.pos)
    (live : P.Live G j.pos.state.val b j.graph j.vertices x)
    (safe : ¬ Detachable j.graph j.vertices x) {L : Finset V}
    (slack : ∀ v ∈ j.vertices, Release G (j.pos.state.val b) v → v ∉ L →
      5 ≤ degIn G j.vertices v) :
    ∃ D T, (board h b).active j D x ∧ Choices G j.pos.state.val b j.graph j.vertices x T ∧
      (∀ z ∈ T, (board h b).Pick G p j.pos D x z) ∧
      (ColOn G (j.vertices.erase x) 4 → 2 ≤ L.card) := by
  classical
  obtain ⟨hx0,⟨y,sy,xy⟩,no⟩ := live
  let s := j.pos.state.val
  let D := carrier G (anchors G (s (!b)) x)
  have c := j.pos.state.property
  have rx : Release G (s b) x :=
    ⟨j.witness.sub hx0.1,(j.witness.saturated (c.1.1.1 b).1 (m.degree_le _) hx0.1 hx0.2.ge).1⟩
  have ry : Release G (s b) y :=
    ⟨j.witness.sub sy.1,(j.witness.saturated (c.1.1.1 b).1 (m.degree_le _) sy.1 sy.2.ge).1⟩
  have id : releaseGroup G (s b) x = j.pos.row D := sel.read_group m c rx rfl
  have hx := id.le (mem_filter.mpr ⟨rx.1,rx,.inl rfl⟩)
  have hy := id.le (mem_filter.mpr ⟨ry.1,ry,.inr (j.witness.edges xy)⟩)
  obtain ⟨T,a⟩ := (sel.group_cases m c j.witness hx0 sy xy).2.resolve_left no
  obtain ⟨U,allow⟩ := (board h b).extend ok (i := D) (T := T)
    (show P.Ready G r K s b (j.pos.row D) D T by rw [← id]; exact a)
  have rd : P.Ready G r K s b (j.pos.row D) D U := allow.1
  obtain ⟨v,vf,w,wf,ne,xv,xw,vd,wd,lv,lw⟩ :=
    rd.qualifies m sel j.witness hx0 hx (one_lt_card.mpr ⟨x,hx,y,hy,xy.ne⟩)
  have sat := (j.witness.saturated (c.1.1.1 b).1 (m.degree_le _) hx0.1 hx0.2.ge).2.2.1
  have data (z) (k : z ∈ ({v,w} : Finset V)) :
      z ∈ fixed G s b ∧ G.Adj x z ∧ z ∉ D ∧ degIn G (j.pos.row D ∪ U) z ≤ (j.pos.row D).card := by
    rcases mem_insert.mp k with rfl | e
    · exact ⟨vf,xv,vd,lv⟩
    rw [mem_singleton.mp e]
    exact ⟨wf,xw,wd,lw⟩
  have hit (z) (k : z ∈ ({v,w} : Finset V)) :=
    mem_anchors.mp (sat.ge (mem_anchors.mpr ⟨(mem_filter.mp (data z k).1).1,(data z k).2.1⟩))
  refine ⟨D,{v,w},⟨hx,⟨hx0.1,hx0.2.ge,safe⟩,y,hy,sy,xy⟩,⟨by simp [ne],?_⟩,?_,?_⟩
  · intro z k
    obtain ⟨zw,e⟩ := hit z k
    exact ⟨(data z k).1,zw,e,(fixed_low m c.1.1.1 j.witness zw (data z k).1).1⟩
  · intro z k
    obtain ⟨f,e,qual⟩ := data z k
    exact ⟨(fixed_eq m sel sink j.pos.path).le f,e,U,allow,qual⟩
  have many := one_lt_card.mpr ⟨x,hx,y,hy,xy.ne⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by rw [← rd.size] at many; omega)
  obtain ⟨_,_,walk,test⟩ := rd.domain.depart m sel (sink_at sink j.pos.path)
    j.witness hx0.1 hx0.2.ge (.inl safe) (mem_union_left _ hx) (mem_union_left _ hy)
    (rd.here hy) xy.ne.symm (mem_union_right _ ha) (rd.away ha) slack
  have out : a ∉ j.vertices.erase x := fun k => Finset.disjoint_right.mp (c.1.1.1 b).1.disj
    (rd.away ha) (j.witness.sub (mem_of_mem_erase k))
  apply walk.two_lows (test _ (mem_inter.mpr ⟨mem_union_right _ ha,by simp [exchange]⟩)) out
  have tr := rd.domain.trial m sel (mem_union_left _ hx) (rd.here hx)
    (mem_union_right _ ha) (rd.away ha)
  have sub : anchors G (j.vertices.erase x) a ⊆ anchors G (s b) x := by
    intro u hu
    obtain ⟨k,e⟩ := mem_anchors.mp hu
    obtain ⟨diff,uw⟩ := mem_erase.mp k
    exact mem_anchors.mpr ⟨j.witness.sub uw,tr.sees m sel j.witness uw diff e⟩
  have dis : Disjoint (anchors G (j.vertices.erase x) a) ({v,w} : Finset V) := by
    apply Finset.disjoint_left.mpr
    intro z hz k
    obtain ⟨_,_,out,few⟩ := data z k
    exact rd.excludes m sel ha out (mem_anchors.mp hz).2 few j.witness (hit z k).1
  have le := card_le_card (union_subset sub (show ({v,w} : Finset V) ⊆ anchors G (s b) x from
    fun z k => mem_anchors.mpr ⟨(mem_filter.mp (data z k).1).1,(data z k).2.1⟩))
  rw [card_union_of_disjoint dis] at le
  have five : (anchors G (s b) x).card = 5 :=
    ((c.1.1.1 b).1.opposite (m.degree_le _) rx.1 rx.2).1
  simp only [five,card_insert_of_notMem (show v ∉ ({w} : Finset V) by simp [ne]),card_singleton] at le
  unfold degIn
  omega

#print axioms choices
end Report
end ThreeEdges.Support.Policy
