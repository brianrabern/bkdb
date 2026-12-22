import Reverse.Walk

/-! The ordinary moves are all available, including a change of designation
at a newly formed clean four-clique. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T E : Finset V} {x y z : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

def Board.J (b : Board V) := insert b.y b.D

structure Play (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) (E : Finset V)
    : Prop where
  ready : Ready G b
  free : ¬ Member G b.X b.y
  opt : Ordinary G b.J b.y b.X E

theorem Ready.play (r : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (o : ¬ Member G b.X b.y) : ∃ E, Play G b E := by
  obtain ⟨E,m⟩ := r.focus.stable.ordinary g f r.focus.rem o
  exact ⟨E,r,o,m⟩

theorem Play.arrival (p : Play G b E) (h : z ∈ E) :
    Stable G (b.J.erase z) b.X ∧ z ∈ removable G (b.J.erase z)ᶜ 3 ∧
    ¬ Member G b.X z ∧ b.U = (b.J.erase z)ᶜ.erase z := by
  have m := p.ready.focus.rem
  have t : b.J.erase b.y = b.D := Board.outside (b := b) m
  obtain ⟨s,r,o⟩ := p.opt.away (by rw [t]; exact p.ready.focus.stable)
    (mem_insert_self ..) (by rw [t]; exact m) h
  exact ⟨s,r,o,(Board.opened (b := b) m).trans (dual (p.opt.menu.sub h)).symm⟩

theorem Play.release (p : Play G b E) (g : Minimum G) (f : G.CliqueFree 7)
    (h : z ∈ E) (q : Clean G b.X (b.J.erase z)ᶜ Q)
    (u : Permitted G univ Q x) :
    Label G (Q.erase z) (roof G Q) ∧ Step G b ⟨b.J.erase z,b.X,x⟩ b.y z := by
  obtain ⟨s,r,o,m⟩ := p.arrival h
  obtain ⟨l,k,e⟩ := p.ready.off g f s r m q u
  exact ⟨l,k,e,p.ready.focus.rem,r,m,iff_of_false p.free o⟩

theorem Play.enter (p : Play G b E) (g : Minimum G) (f : G.CliqueFree 7)
    (h : z ∈ E) : ∃ x, Step G b ⟨b.J.erase z,b.X,x⟩ b.y z := by
  obtain ⟨s,r,o,m⟩ := p.arrival h
  by_cases n : ∃ Q, Clean G b.X (b.J.erase z)ᶜ Q
  · obtain ⟨Q,q⟩ := n
    have a := q.toBlock.active s g f q.free
    obtain ⟨x,_,u⟩ := a.release3 g Subset.rfl (by rw [q.four.card_eq]; decide)
    exact ⟨x,(p.release g f h q u).2⟩
  have v : Valid G ⟨b.J.erase z,b.X,z⟩ :=
    ⟨s,r,fun _ q => False.elim (n ⟨_,q⟩)⟩
  obtain ⟨k,e⟩ := p.ready.transfer v (SameGroups.refl _ _) (congrArg (tags G b.X) m)
  exact ⟨z,k,e,p.ready.focus.rem,r,m,iff_of_false p.free o⟩

theorem Play.contact (p : Play G b E) (g : Minimum G) (f : G.CliqueFree 7)
    (h : z ∈ E) (m : Member G b.X x) (e : G.Adj z x) :
    x ∈ removable G (b.J.erase z)ᶜ 3 := by
  obtain ⟨s,r,o,_⟩ := p.arrival h
  have t := s.low g f r o
  have u : x ∈ (b.J.erase z)ᶜ :=
    mem_compl.mpr fun k => miss_of_deg t.2.1 _ (m.cover s.marks.nodes k) e
  exact low_propagates (s.split.1.not_three g) r t.1.le u e

theorem Stable.contacts (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7)
    (r : z ∈ removable G Dᶜ 3) (o : ¬ Member G X z)
    (m : Member G X x) (e : G.Adj z x) : x ∈ removable G Dᶜ 3 := by
  have t := s.low g f r o
  have u : x ∈ Dᶜ := mem_compl.mpr fun k => miss_of_deg t.2.1 _ (m.cover s.marks.nodes k) e
  exact low_propagates (s.split.1.not_three g) r t.1.le u e

end BK9.Reverse
