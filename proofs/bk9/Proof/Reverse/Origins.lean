import Reverse.Shape

/-! Last priority. Every effective vertex that is not charged is an
original member of a labelled, isolated triangle. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L J : Finset V} {x y z p q : V}
  {a b c d : Board V}

theorem Top.clear (t : Top G a b) (g : Minimum G) (f : G.CliqueFree 7) (n : Nested) :
    ¬ Touch G a.X b.y ∧ ¬ Member G b.X b.y := by
  obtain ⟨Q,u⟩ := t.clean g f n
  have h := u.toBlock.contains t.reach.ready.focus.rem
  exact ⟨mt t.reach.agree.groups.touch.mp (u.clear t.reach.ready.focus.stable g f h),u.free _ h⟩

theorem Last.decrease (l : Last G a b) (t : Top G a c)
    (hz : z ∈ c.H) (h : b.U = c.H.erase z)
    (p : Origin G a c.y) : Origin G a z := by
  have cy := (mem_removable.mp t.reach.ready.focus.rem).1
  have k := l.few c t
  rw [h] at k
  change _ ≤ count (Origin G a) (c.H.erase c.y) at k
  have d := count_swap (Origin G a) hz
  have e := count_swap (Origin G a) (show c.y ∈ c.H from cy)
  by_contra o
  simp [p,o] at d e
  omega

theorem Last.origin (l : Last G a b) (g : Minimum G) (f : G.CliqueFree 7) (n : Nested)
    (w : Play G b E) (h : z ∈ E) (u : ¬ Charged G a z) : Origin G a z := by
  obtain ⟨x,s⟩ := w.enter g f h
  have y := (l.toTop.clear g f n).1
  have fy : ¬ Fresh G a b.y := fun v => y v.2.2
  have t := l.toTop.keep s w.free fy u
  obtain ⟨Q,q⟩ := t.clean g f n
  have p := t.reach.ready.focus.use Q q
  obtain ⟨st,r,o,eq⟩ := w.arrival h
  have zq := q.toBlock.contains r
  have ac := q.toBlock.active st g f q.free
  have tag := q.tag st g f zq
  have lab := (w.release g f h q p).1
  have pres : Present G b (roof G Q) :=
    ⟨Q.erase z,mem_tags.mpr (by rw [eq]; exact tag),lab⟩
  obtain ⟨T,ts,tl⟩ := (l.reach.agree.labels _).mpr pres
  by_contra no
  have outside : z ∉ T := fun v => no ⟨T,ts,v,_,tl⟩
  obtain ⟨v,vt,vp⟩ := tl.return_original ac q.toBlock zq outside st.split g f r w.opt.menu h
  have step := (w.release g f h q vp).2
  have k := l.toTop.keep step w.free fy u
  have old : Origin G a v := ⟨T,ts,vt,_,tl⟩
  exact no (l.decrease k (mem_removable.mp r).1 eq old)

theorem Tag.reference (t : Tag G a.X a.U T) (tx : x ∈ T)
    (hz : Origin G a z ∨ Charged G a z) (e : G.Adj x z)
    (g : Minimum G) (f : G.CliqueFree 7) (h : Ready G a) : z ∈ T := by
  rcases hz with ⟨S,s,ys,_⟩|⟨v,o,p,m,adj,_⟩
  · exact t.closed _ tx _ ((mem_tags.mp s).sub ys) e
  have yn : z ≠ a.y := by
    rintro rfl
    by_cases old : Tag G a.X a.H T
    · have zt := old.closed x tx _ v e
      exact old.clear _ zt ⟨p,m,adj⟩
    have q := t.complete h.focus.rem h.focus.stable g f old
    exact q.clear h.focus.stable g f (mem_insert_self ..) ⟨p,m,adj⟩
  exact t.closed _ tx _ (mem_erase.mpr ⟨yn,v⟩) e

theorem Tag.no_charge (t : Tag G a.X a.U T) (tx : x ∈ T) : ¬ Charged G a x := by
  rintro ⟨_,_,_,m,e,_⟩
  exact t.clear _ tx ⟨_,m,e⟩

end BK9.Reverse
