import Reverse.First

/-! A putative subset of charged effective vertices of minimum degree two.
The argument does not require a choice of component or parity of a cycle. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L : Finset V} {x y z p q : V}
  {a b c d : Board V} {i j : ℕ}

structure Ring (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V)
    (E T : Finset V) : Prop where
  goal : Displaced G a b
  play : Play G b E
  sub : T ⊆ E
  charged : ∀ x ∈ T, Charged G a x
  degree : ∀ x ∈ T, 2 ≤ degIn G T x

namespace Ring

theorem first (t : Ring G a b E T) (n : T.Nonempty) : ∃ i c, First G a T i c := by
  obtain ⟨x,hx⟩ := n
  have e := t.degree x hx
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (anchors G T x).card from by
    unfold degIn at e; omega)
  obtain ⟨zt,xz⟩ := mem_anchors.mp hz
  have u : T ⊆ b.J := t.sub.trans t.play.opt.menu.sub
  have v : T ⊆ a.H := fun _ h => (t.charged _ h).1
  by_cases h : x ∈ b.H
  · have eq := (mem_insert.mp (u hx)).resolve_right (mem_compl.mp h)
    have zd := (mem_insert.mp (u zt)).resolve_left (by grind)
    exact first_exists t.goal.reach.choose_spec v zt (fun g => mem_compl.mp g zd)
  exact first_exists t.goal.reach.choose_spec v hx h

theorem contact (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (xt : x ∈ T) (m : Member G a.X p) (e : G.Adj x p) :
    Original G a p ∧ degIn G T p ≤ 2 := by
  obtain ⟨y,s⟩ := t.play.enter g f (t.sub xt)
  have w := t.goal.keep s t.play.free
  have r := t.play.contact g f (t.sub xt) (t.goal.reach.agree.groups.member.mp m) e
  have pm := w.reach.agree.groups.member.mp m
  have d : T.erase x ⊆ b.J.erase x := erase_subset_erase _ (t.sub.trans t.play.opt.menu.sub)
  have o := pm.outside w.reach.ready r g d (fun z hz l =>
    (t.charged _ (mem_erase.mp hz).2).2.1 (w.reach.agree.groups.member.mpr l))
  have up : degIn G T p ≤ degIn G (T.erase x) p + 1 := by
    have k := degIn_insert_of_notMem (G := G) (x := p) (notMem_erase x T)
    rw [insert_erase xt,ite_eq_left e.symm] at k
    omega
  exact ⟨w.original g f r pm,by omega⟩

theorem at_first (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (k : First G a T i c) (xt : x ∈ T) (r : x ∈ removable G c.H 3) :
    degIn G c.H x = 3 ∧
    (∀ p, Member G a.X p → G.Adj x p → p ∈ c.H) ∧
    (∀ z ∈ T, G.Adj x z → z ∈ removable G c.H 3) := by
  have u := k.walk.ready.focus.stable
  have no := mt k.walk.agree.groups.member.mpr (t.charged x xt).2.1
  have l := u.low g f r no
  exact ⟨l.1,fun _ m e => (mem_removable.mp
    (u.contacts g f r no (k.walk.agree.groups.member.mp m) e)).1,
    fun _ h e => low_propagates (u.split.1.not_three g) r l.1.le ((k.intact g f).1 h) e⟩

theorem only (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (k : First G a T i c) (xt : x ∈ T) (r : x ∈ removable G c.H 3)
    (m : Member G a.X p) (e : G.Adj x p) (n : Member G a.X q) (h : G.Adj x q) : p = q := by
  by_contra ne
  obtain ⟨eq,u,_⟩ := t.at_first g f k xt r
  have d : Disjoint T {p,q} := by
    apply disjoint_left.mpr
    intro v hv k
    have no := (t.charged v hv).2.1
    simp only [mem_insert,mem_singleton] at k
    rcases k with rfl|rfl <;> contradiction
  have sub := union_subset (k.intact g f).1
    (insert_subset (u _ m e) (singleton_subset_iff.mpr (u _ n h)))
  have hi := degIn_mono (G := G) sub x
  rw [degIn_union d,eq] at hi
  have v : ({p,q} : Finset V).card ≤ degIn G {p,q} x := by
    apply card_le_card
    exact fun v hv => mem_anchors.mpr ⟨hv,by
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl <;> assumption⟩
  rw [card_pair ne] at v
  have := t.degree x xt
  omega

theorem paid (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (k : First G a T i c) (xt : x ∈ T) (r : x ∈ removable G c.H 3)
    (m : Member G a.X p) (h : G.Adj x p) :
    ∃ j d L, Entry G a p j d L ∧ x ∈ L ∧ j ≤ i := by
  obtain ⟨_,_,q,n,b,j,d,L,v,l⟩ := t.charged x xt
  have := t.only g f k xt r m h n b
  subst q
  exact ⟨j,d,L,v,l,v.first _ _ k.walk ((t.at_first g f k xt r).2.1 _ m h)⟩

end Ring
end BK9.Reverse
