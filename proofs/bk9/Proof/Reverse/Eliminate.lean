import Reverse.Position

/-! If no charged ordinary vertex can be removed, no group
representative can be removed either. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L : Finset V} {x y z p : V}
  {a b c d : Board V} {i j : ℕ}

theorem degree_two (s : Ready G b) (g : Minimum G) (r : p ∈ removable G b.H 3) :
    2 ≤ degIn G (removable G b.H 3) p := by
  have h := s.focus.stable.split.1
  have bad := h.not_three g
  have cap := (h.degree g r)
  by_cases e : degIn G b.H p = 4
  · exact rem_neighbors bad r e
  change 3 ≤ degIn G b.H p ∧ degIn G b.H p ≤ 4 at cap
  have u : anchors G b.H p ⊆ anchors G (removable G b.H 3) p := by
    intro v hv
    obtain ⟨m,d⟩ := mem_anchors.mp hv
    exact mem_anchors.mpr ⟨low_propagates bad r (by omega) m d,d⟩
  exact (show 2 ≤ degIn G b.H p from by omega).trans (card_le_card u)

theorem Displaced.no_group (t : Displaced G a b) (g : Minimum G) (f : G.CliqueFree 7)
    (n : ∀ x ∈ removable G b.H 3, ¬ Charged G a x)
    (m : p ∈ removable G b.H 3) : ¬ Member G b.X p := by
  classical
  intro mem
  let A := removable G b.H 3
  let Test := fun i : ℕ => ∃ v ∈ A, Member G b.X v ∧ ∃ c, Walk G a i c ∧ v ∈ c.H
  obtain ⟨k,w⟩ := t.reach
  have ex : ∃ i, Test i := ⟨k,p,m,mem,b,w,(mem_removable.mp m).1⟩
  obtain ⟨v,hv,mv,c,u,vc⟩ := Nat.find_spec ex
  obtain ⟨L,sub,cr⟩ := exists_crit c.H (u.ready.focus.stable.split.1.not_three g)
  have e : Entry G a v (Nat.find ex) c L :=
    ⟨u,vc,fun j d l o => Nat.find_min' ex ⟨v,hv,mv,d,l,o⟩,sub,cr⟩
  have vo := t.original g f hv mv
  have sep : Disjoint (anchors G A v) L := by
    apply disjoint_left.mpr
    intro x hx xl
    obtain ⟨xr,vx⟩ := mem_anchors.mp hx
    by_cases mx : Member G a.X x
    · obtain ⟨j,d,s,l,o⟩ := e.earlier vo.1 (sub xl) vx.ne.symm
      exact s.not_ge (Nat.find_min' ex ⟨x,xr,w.agree.groups.member.mp mx,d,l,o⟩)
    have xo : x ∈ a.H := mem_compl.mpr (fun dx =>
      e.no_original g f vo dx mx vx.symm (sub xl))
    exact n _ xr ⟨xo,mx,v,vo.2,vx.symm,_,c,L,e,xl⟩
  have align : Align G b c :=
    ⟨fun Q => (w.agree.groups Q).symm.trans (u.agree.groups Q),
      fun S => (w.agree.labels S).symm.trans (u.agree.labels S)⟩
  obtain ⟨P,pb,pc,sz,adj⟩ := mv.five w.ready (mem_removable.mp hv).1 align u.ready vc
  have dj : Disjoint (anchors G A v ∪ L) P := by
    apply disjoint_left.mpr
    intro x hx xp
    rcases mem_union.mp hx with h|h
    · exact mem_compl.mp (mem_removable.mp (mem_anchors.mp h).1).1 (pb xp)
    exact mem_compl.mp (sub h) (pc xp)
  have lo := e.min_deg vo.1
  have hi := (degIn_le_degree (G := G) (anchors G A v ∪ L ∪ P) v).trans (g.degree_le v)
  rw [degIn_union dj,degIn_union sep] at hi
  have first : 2 ≤ degIn G (anchors G A v) v :=
    (degree_two w.ready g hv).trans (card_le_card (fun _ h =>
      mem_anchors.mpr ⟨h,(mem_anchors.mp h).2⟩))
  have last : P.card ≤ degIn G P v := card_le_card fun x hx => mem_anchors.mpr ⟨hx,adj x hx⟩
  omega

theorem Displaced.clean (t : Displaced G a b) (g : Minimum G) (f : G.CliqueFree 7)
    (n : ∀ x ∈ removable G b.H 3, ¬ Charged G a x) :
    ∃ Q, Clean G b.X b.H Q := by
  have s := t.reach.ready.focus.stable
  have r := t.reach.ready.focus.rem
  have d : ∀ v ∈ removable G b.H 3, degIn G b.H v = 3 :=
    fun v h => (s.low g f h (t.no_group g f n h)).1
  obtain ⟨Q,u,_,c,h⟩ := tight_clique (k := 3) le_rfl (mem_removable.mp r).1
    (s.split.1.not_three g) (mem_removable.mp r).2 (d _ r)
    (fun _ hv hc => (d _ (mem_removable.mpr ⟨hv,hc⟩)).le)
  have q : Block G b.H Q := ⟨u,c,h⟩
  exact ⟨Q,q,fun _ hx => t.no_group g f n (q.rem s.split.1 g hx)⟩

end BK9.Reverse
