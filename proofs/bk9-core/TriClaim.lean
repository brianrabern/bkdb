import TriFirst

/-! Each active triangle owns two different components. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v i j k r : V} {f g : V → C} {n : ℕ}


noncomputable def liveQ (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C) (r : V) :=
  (univ : Finset (Finset V)).filter fun Q => Triple G Q ∧ ∃ n, At G f r Q n

noncomputable def field (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C) (r : V) :=
  univ.filter fun x => G.degree x ≤ 4 ∧ ∃ n g, Trace G f r n g x

noncomputable def entry (m : Q ∈ liveQ G f r) : Entry G f r Q := by
  classical
  let a := (mem_filter.mp m).2
  let s := Nat.find_spec a.2
  exact ⟨a.1,Nat.find a.2,s.choose_spec.2.choose,s.choose,s.choose_spec.1,
    s.choose_spec.2.choose_spec,fun _ => Nat.find_min' a.2⟩

theorem Entry.present (A : Entry G f r Q) : Q ∈ liveQ G f r :=
  mem_filter.mpr ⟨mem_univ _,A.T,A.n,A.i,A.mi,A.g,A.trace⟩

theorem Mark.live {b : C} (p : Mark G f r Q j y b) (T : Triple G Q)
    (H : Search G f r) (l : y ∈ field G f r) : Q ∈ liveQ G f r := by
  refine mem_filter.mpr ⟨mem_univ _,T,?_⟩
  obtain ⟨m,⟨k,mk,n,t⟩,s,_⟩ := p
  obtain ⟨_,_,a,g,w⟩ := mem_filter.mp l
  obtain ⟨e,o⟩ := mem_sdiff.mp s
  by_contra miss
  exact excluded H T m mk n t (routeBefore w m mk (fun v h => (miss ⟨v,h⟩).elim) o)
    o ((mem_neighborFinset ..).mp e)

theorem Turn.extend {F : V → C} (p : Turn G Q F i g x) (H : Search G f r)
    (m : i ∈ Q) (T : Triple G Q) (w : Trace G f r n F i) :
    ∃ a, Trace G f r a g x := by
  induction p with
  | start => exact ⟨_,w⟩
  | @pivot v a b q _ s ih =>
    obtain ⟨_,l⟩ := ih
    have ma := (q.good m (w.hole H)).1
    exact ⟨_,l.step s (allowHigh H (T.high a ma) _)⟩

variable {F : V → C}

theorem Entry.reached (A : Entry G f r Q) (H : Search G f r)
    (d : y ∈ donors G Q A.g A.i j) : y ∈ field G f r := by
  obtain ⟨o,g,p,s⟩ := donor_iff.mp d
  have m := (p.good A.mi (A.trace.hole H)).1
  obtain ⟨b,w⟩ := p.extend H A.mi A.T A.trace
  exact mem_filter.mpr ⟨mem_univ _,A.T.low H.cap ⟨o,j,m,s.1⟩,_,_,
    w.step s (allowHigh H (A.T.high _ m) _)⟩

noncomputable def Entry.own (A : Entry G f r Q) :=
  (Q.erase A.i).biUnion (donors G Q A.g A.i)

theorem Entry.read (A : Entry G f r Q) (H : Search G f r) (quiet : Quiet G f r Q) (mj : j ∈ Q.erase A.i)
    (d : y ∈ donors G Q A.g A.i j) : ∃ b, Mark G f r Q j y b := by
  obtain ⟨a,b,s⟩ := A.mark H quiet (mem_erase.mp mj).2 (mem_erase.mp mj).1
  obtain ⟨_,_,n,g,p⟩ := mem_filter.mp (A.reached H d)
  have eq := (s.protect H quiet A.T p).2.2 (mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr
    (exits d),(donor_iff.mp d).1⟩)
  exact ⟨b,eq.symm ▸ s⟩

theorem fieldSingle (H : Search G f r) (T : Triple G Q) (m : x ∈ field G f r) : Single G Q x := by
  obtain ⟨_,l,_,_,w⟩ := mem_filter.mp m
  exact H.single Q T w.slides (T.off l)

theorem Entry.size (A : Entry G f r Q) (H : Search G f r) (quiet : Quiet G f r Q) : #A.own = 2 := by
  have h := A.trace.hole H
  have t := A.thin H quiet
  have one := (sharp H.bad A.T A.mi h (t.few A.T A.mi h)).2.2.1
  have dis : (↑(Q.erase A.i) : Set V).PairwiseDisjoint (donors G Q A.g A.i) := by
    intro a ma b mb d
    exact disjoint_left.mpr fun y l k =>
      d (fieldSingle H A.T (A.reached H l) a (mem_erase.mp ma).2 b
        (mem_erase.mp mb).2 (exits l) (exits k))
  rw [own,card_biUnion dis,sum_congr rfl (fun a m => one a (mem_erase.mp m).2),
    sum_const,smul_eq_mul,card_erase_of_mem A.mi,A.T.size]

theorem fieldLow (m : x ∈ field G f r) : G.degree x ≤ 4 := (mem_filter.mp m).2.1

theorem fieldPath (m : x ∈ field G f r) (l : y ∈ field G f r)
    (p : Reach G (field G f r) x y) :
    (lows G).Reachable ⟨x,fieldLow m⟩ ⟨y,fieldLow l⟩ := by
  induction p with
  | refl => exact .rfl
  | tail e k ih => exact (ih (Reach.mem e m)).trans (SimpleGraph.Adj.reachable k.1)

theorem Entry.apart (A : Entry G f r Q) (H : Search G f r) (quiet : Quiet G f r Q)
    (a : x ∈ A.own) (b : y ∈ A.own) (d : x ≠ y) : ¬Reach G (field G f r) x y := by
  obtain ⟨u,mu,s⟩ := mem_biUnion.mp a
  obtain ⟨v,mv,t⟩ := mem_biUnion.mp b
  have h := A.trace.hole H
  have thin := A.thin H quiet
  have l := (mem_erase.mp mu).2
  have w := (mem_erase.mp mv).2
  have ne : u ≠ v := by
    rintro rfl
    have one := (sharp H.bad A.T A.mi h (thin.few A.T A.mi h)).2.2.1
    exact d (card_le_one.mp (one _ l).le _ s _ t)
  obtain ⟨g,p,_⟩ := thin.mobile A.T A.mi h s w A.mi ne.symm (mem_erase.mp mu).1.symm
  have k := A.reached H s
  have o := A.reached H t
  intro path
  have j := (p.lowPath H.bad A.T H.cap w A.mi (mem_erase.mp mv).1 (fieldLow k) (fieldLow o)
    (fieldPath k o path)).mp (exits t).symm
  exact (mem_erase.mp mv).1 (fieldSingle H A.T o _ w _ A.mi (exits t) j.symm)

theorem Entry.avoids (A : Entry G f r Q) (D : Entry G f r R)
    (ne : Q ≠ R) (le : A.n ≤ D.n) (mj : j ∈ R) (mk : k ∈ R)
    (a : x ∈ A.own) (H : Search G f r) : ∃ g, Route G j k f r g x := by
  have off (b) (l : b ∈ Q) : b ∉ R := fun e => ne (A.T.same D.T l e)
  have init := routeBefore A.trace mj mk (fun t h => le.trans (D.least t h)) (off _ A.mi)
  obtain ⟨u,l,s⟩ := mem_biUnion.mp a
  obtain ⟨o,w,p,b⟩ := donor_iff.mp s
  have nx := D.T.off (fieldLow (A.reached H s))
  have travel {g v} (run : Turn G Q A.g A.i g v) : Route G j k f r g v := by
    induction run with
    | start => exact init
    | pivot _ m e ih =>
      exact ih.step (fun z => off _ m (z.symm ▸ mj))
        (fun z => off _ m (z.symm ▸ mk)) e
  exact ⟨_,(travel p).step (fun z => nx (z.symm ▸ mj)) (fun z => nx (z.symm ▸ mk)) b⟩

theorem Entry.before (A : Entry G f r Q) (D : Entry G f r R) (H : Search G f r) (quiet : Quiet G f r R)
    (ne : Q ≠ R) (le : A.n ≤ D.n) (a : x ∈ A.own) (b : y ∈ D.own) :
    ¬Reach G (field G f r) x y := by
  obtain ⟨u,_,s⟩ := mem_biUnion.mp a
  obtain ⟨v,mv,t⟩ := mem_biUnion.mp b
  obtain ⟨_,l,⟨z,m,d,tw⟩,_⟩ := D.read H quiet mv t
  obtain ⟨g,p⟩ := A.avoids D ne le l m a H
  have k := A.reached H s
  have o := D.reached H t
  intro path
  have h := tw.follows H.bad D.T H.cap l m d p
  have e := (h.lowPath H.bad D.T H.cap l m d (fieldLow k) (fieldLow o)
    (fieldPath k o path)).mp (exits t).symm
  exact d (fieldSingle H D.T o _ l _ m (exits t) e.symm)

end Reopen.Door.Clear.Tri
