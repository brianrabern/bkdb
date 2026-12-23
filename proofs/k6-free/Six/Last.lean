import Six.Separation

/-! # The last drop and the tail with the old centre below three -/
open Finset
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R A B I L M N S T U C W : Finset V} {x p q u : V}

theorem Run.append (l : Run G U I L M N) (r : Run G U M N A B) : Run G U I L A B := by
  induction l with
  | stop => exact r
  | step s c h b n pos _ ih => exact .step s c h b n pos (ih r)

/-- A critical run with p below degree three in every state. -/
inductive LowRun (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (p : V) :
    Finset V → Finset V → Finset V → Finset V → Prop
  | stop {I L : Finset V} (low : degIn G I p ≤ 2) : LowRun G U p I L I L
  | step {I L A B S T : Finset V} {x q : V} (low : degIn G I p ≤ 2)
      (s : S ⊆ I) (c : Crit G 3 S) (h : High G S x)
      (b : Active G I L x T) (n : ¬ Touch G U x) (pos : q ∈ T)
      (rest : LowRun G U p (enter I x q) (turn L x q) A B) : LowRun G U p I L A B

theorem LowRun.run (l : LowRun G U p I L A B) : Run G U I L A B := by
  induction l with
  | stop => exact .stop
  | step _ s c h b n pos _ ih => exact .step s c h b n pos ih

theorem LowRun.low (l : LowRun G U p I L A B) : degIn G I p ≤ 2 := by
  cases l <;> assumption

/-- Include the actual departing step, not just an available exchange. -/
structure LastStep (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (p : V) (I L S A B : Finset V) : Prop where
  three : degIn G I p = 3
  drop : DropAt G (insert p U) p I L S
  tail : ∃ x T q, S ⊆ I ∧ Crit G 3 S ∧ High G S x ∧ Active G I L x T ∧
    ¬ Touch G U x ∧ q ∈ T ∧ G.Adj p x ∧ LowRun G U p (enter I x q) (turn L x q) A B

theorem LastStep.run (l : LastStep G U p I L S A B) : Run G U I L A B := by
  obtain ⟨_,_,_,s,c,h,b,n,pos,_,rest⟩ := l.tail
  exact .step s c h b n pos rest.run

variable (d : ∀ v, G.degree v ≤ 6) (f : G.CliqueFree 3)
include d f

/-- Work from the end, so an excursion back to degree three resets the cut. -/
theorem Run.finish (r : Run G U I L A B) (a : Active G J R p U)
    (piece : Piece G L U) (pi : p ∈ I) (low : degIn G A p ≤ 2) :
    LowRun G U p I L A B ∨
    ∃ M N D, Run G U I L M N ∧ Piece G N U ∧ LastStep G U p M N D A B := by
  induction r with
  | stop => exact .inl (.stop low)
  | @step I L A B S T x q s c h b n pos rest ih =>
    have ne : x ≠ p := by
      obtain ⟨i,j,g⟩ := a.touches d
      exact fun z => n ⟨i,j,z ▸ g⟩
    have dis := b.away d ⟨piece.sub,piece.closed⟩ n
    have keep := fun z (i : z ∈ T) => b.stays piece dis i
    have stay : ∀ z, p ∈ enter I x z := fun _ => mem_insert_of_mem (mem_erase.mpr ⟨ne.symm,pi⟩)
    rcases ih (keep q pos) (stay q) low with tail|⟨M,N,D,pre,fixed,w⟩
    · by_cases small : degIn G I p ≤ 2
      · exact .inl (.step small s c h b n pos tail)
      have next := tail.low
      have l := new_degree (t := p) b pos
      have e : G.Adj p x := by by_contra miss; simp only [miss,↓reduceIte] at l; omega
      have three : degIn G I p = 3 := by simp only [e,↓reduceIte] at l; omega
      exact .inr ⟨I,L,S,.stop,piece,three,a.fall d f piece pi s c h b n e three,
        x,T,q,s,c,h,b,n,pos,e,tail⟩
    exact .inr ⟨M,N,D,.step s c h b n pos pre,fixed,w⟩

/-- Any trace can be cut again at the last drop, keeping the same
final critical subset and the same high edge witness. -/
theorem Trace.recut (r : Trace G J R C p) :
    ∃ z : Trace G J R C p, z.A = r.A ∧ z.B = r.B ∧ z.D = r.D ∧ z.t = r.t ∧
      Run G (C.erase p) r.I r.L z.I z.L ∧ LastStep G (C.erase p) p z.I z.L z.S z.A z.B := by
  obtain ⟨_,sub,c,l,_⟩ := r.before
  have ps := (low_mem.mp l).1
  obtain ⟨M,N,a,pre⟩ := r.atStart
  rcases r.last.finish d f a r.piece (sub ps) (r.old_low d f).2 with low|⟨K,H,D,run,w,h⟩
  · have := (c.le_degIn ps).trans ((degIn_mono (G := G) sub p).trans low.low)
    omega
  have drop := h.drop
  rw [insert_erase r.root] at drop
  exact ⟨⟨K,H,D,r.A,r.B,r.D,r.t,r.root,r.first.append (run.relax (empty_subset _)),
    h.run,w,drop,⟨M,N,a,pre.append run⟩,r.active,r.twin,r.sub,r.crit,r.high,r.mate⟩,
    rfl,rfl,rfl,rfl,run,h⟩

/-- Both the neighbours on the unrestricted side and the entire
components contacted on the bipartite side agree. -/
def Frozen (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (I L A B : Finset V) :=
  anchors G I u = anchors G A u ∧ ∀ W, Touch G W u → (Piece G L W ↔ Piece G B W)

omit d f [Fintype V] [DecidableEq V] in
theorem Frozen.trans (l : Frozen G u I L M N) (r : Frozen G u M N A B) :
    Frozen G u I L A B :=
  ⟨l.1.trans r.1,fun W h => (l.2 W h).trans (r.2 W h)⟩

/-- If the departing root misses u, the whole active path misses u.
An exchange with any contact would make u high on the protected path. -/
theorem Active.freeze (a : Active G J R p U) (piece : Piece G L U)
    (pu : G.Adj p u) (touch : Touch G U u) (ui : u ∈ I) (three : degIn G I u = 3)
    (b : Active G I L x T) (n : ¬ Touch G U x) (pos : q ∈ T) (miss : ¬ G.Adj u x) :
    Frozen G u I L (enter I x q) (turn L x q) := by
  have ne : u ≠ x := by intro z; rw [z,b.high.2] at three; contradiction
  have away := b.away d ⟨piece.sub,piece.closed⟩ n
  have none : ∀ i ∈ T, ¬ G.Adj u i := by
    intro i hi e
    have l := new_degree (t := u) b hi
    simp only [miss,e,↓reduceIte] at l
    exact a.protect d f (b.rotate d f hi).opt (b.stays piece away hi) touch pu
      ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne,ui⟩),by omega⟩
  constructor
  · ext i
    rw [mem_anchors,mem_anchors,enter,mem_insert,mem_erase]
    have := none q pos
    grind only
  rintro W ⟨w,hw,g⟩
  constructor
  · intro h
    apply b.stays h _ pos
    exact disjoint_left.mpr fun _ i j => none w ((b.piece.eq h i j).symm ▸ hw) g
  intro h
  apply b.back pos h
  refine disjoint_left.mpr fun _ i j => ?_
  have eq := (b.rotate d f pos).piece.eq h i j
  have wt : w ∈ turn T x q := eq.symm ▸ hw
  exact none w ((mem_insert.mp (mem_erase.mp wt).2).resolve_left (fun k => miss (k ▸ g))) g

theorem LowRun.freeze (run : LowRun G U p I L A B) (a : Active G J R p U)
    (piece : Piece G L U) (pi : p ∈ I)
    (pu : G.Adj p u) (touch : Touch G U u) (ui : u ∈ I) (three : degIn G I u = 3) :
    Frozen G u I L A B := by
  induction run with
  | stop => exact ⟨rfl,fun _ _ => Iff.rfl⟩
  | @step I L A B S T x q low s c h b n pos rest ih =>
    have miss : ¬ G.Adj u x := fun e => (a.exclude d f b.opt piece pi low s c).2 u pu touch
      (critical_neighbour d b.opt s h ui e.symm)
    have z := a.freeze d f piece pu touch ui three b n pos miss
    have ne : p ≠ x := by
      obtain ⟨i,j,g⟩ := a.touches d
      exact fun l => n ⟨i,j,l ▸ g⟩
    have ux : u ≠ x := fun l => n (l ▸ touch)
    refine z.trans (ih (b.stays piece (b.away d ⟨piece.sub,piece.closed⟩ n) pos)
      (mem_insert_of_mem (mem_erase.mpr ⟨ne,pi⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨ux,ui⟩)) ?_)
    change (anchors G (enter I x q) u).card = 3
    rw [← z.1]
    exact three

abbrev Trace.Final (r : Trace G J R C p) :=
  LastStep G (C.erase p) p r.I r.L r.S r.A r.B

/-- Neither disjointness nor a second twin is needed. -/
theorem Trace.Final.freeze {r : Trace G J R C p} (last : r.Final)
    (out : u ∉ C) (ends : Ends G C u) (pu : G.Adj p u) :
    Frozen G u r.I r.L r.A r.B := by
  obtain ⟨_,_,a,_⟩ := r.atStart
  obtain ⟨x,T,q,s,_,_,b,n,pos,px,rest⟩ := last.tail
  have touch := touch_erase ends p
  obtain ⟨us,ud⟩ := low_mem.mp (r.before.2.2.2.2 u out ends pu)
  have ui := s us
  have three : degIn G r.I u = 3 := by
    have ne : degIn G r.I u ≠ 4 := fun t => a.protect d f b.opt r.piece touch pu ⟨ui,t⟩
    have := max_four d b.opt ui
    have := degIn_mono (G := G) s u
    omega
  have z := a.freeze d f r.piece pu touch ui three b n pos (no_common f px pu.symm)
  have ux : u ≠ x := fun l => n (l ▸ touch)
  refine z.trans (rest.freeze d f a (b.stays r.piece
    (b.away d ⟨r.piece.sub,r.piece.closed⟩ n) pos)
    (mem_insert_of_mem (mem_erase.mpr ⟨px.ne,s (low_mem.mp r.before.2.2.2.1).1⟩))
    pu touch (mem_insert_of_mem (mem_erase.mpr ⟨ux,ui⟩)) ?_)
  change (anchors G (enter r.I x q) u).card = 3
  rw [← z.1]
  exact three

/-- The original component of a vertex that changes sides must
itself become an active path. Trace that path back to the start. -/
theorem Run.arrival (run : Run G U I L A B) (o : Opt G A B)
    (inL : u ∈ L) (inA : u ∈ A) :
    ∃ W, Piece G L W ∧ u ∈ W ∧ ∃ K H y, Active G K H y W := by
  induction run with
  | stop => exact (disjoint_left.mp o.1.1 inA inL).elim
  | @step I L A B S T x q s c h b n pos rest ih =>
    by_cases ut : u ∈ T
    · exact ⟨T,b.piece,ut,I,L,x,b⟩
    have uq : u ≠ q := fun e => ut (e ▸ pos)
    obtain ⟨W,w,uw,act⟩ := ih o (mem_erase.mpr ⟨uq,mem_insert_of_mem inL⟩) inA
    refine ⟨W,b.back pos w ?_,uw,act⟩
    refine disjoint_left.mpr fun _ i j => ?_
    have eq := (b.rotate d f pos).piece.eq w i j
    have m : u ∈ turn T x q := eq.symm ▸ uw
    exact ut ((mem_insert.mp (mem_erase.mp m).2).resolve_left (fun l => b.out (l ▸ inL)))

/-- The final root forces an incoming neighbour. Its component at
the last cut avoids every outside double contact adjacent to p. -/
theorem Trace.Final.arrival {r : Trace G J R C p} (last : r.Final) :
    ∃ w ∈ r.D, G.Adj r.t w ∧ G.degree w = 6 ∧
      ∃ W, Piece G r.L W ∧ w ∈ W ∧ (∃ K H y, Active G K H y W) ∧
        Disjoint W (C.erase p) ∧
        ∀ u ∉ C, Ends G C u → G.Adj p u → ¬ Touch G W u := by
  obtain ⟨opt,s,_,lp,_⟩ := r.before
  have pi := s (low_mem.mp lp).1
  obtain ⟨i,hi,e⟩ := r.active.touches d
  have ti : r.t ∈ r.I := by
    have all : r.t ∈ r.I ∪ r.L := opt.1.2.1.symm ▸ mem_univ _
    exact (mem_union.mp all).resolve_right fun l =>
      r.active.notT (r.piece.closed _ hi _ l e.symm)
  have ne : degIn G r.I r.t ≠ 4 := by
    intro m
    obtain ⟨T,b⟩ := activity d f opt ⟨ti,m⟩
    have eq := b.piece.eq r.piece (b.sees (r.piece.sub hi) e) hi
    subst T
    obtain ⟨_,_,a,_⟩ := r.atStart
    have := (b.other d f a r.ne.symm).2.2
    have := last.three
    omega
  obtain ⟨w,wd,wi⟩ := exists_mem_notMem_of_card_lt_card
    (show (anchors G r.I r.t).card < (anchors G r.D r.t).card from
      (show degIn G r.I r.t < degIn G r.D r.t by
        have := max_four d opt ti
        rw [r.high.2]
        omega))
  obtain ⟨m,g⟩ := mem_anchors.mp wd
  have out : w ∉ r.I := fun h => wi (mem_anchors.mpr ⟨h,g⟩)
  have wl : w ∈ r.L := (mem_union.mp (show w ∈ r.I ∪ r.L by rw [opt.1.2.1]; simp)).resolve_left out
  obtain ⟨W,b,hw,z⟩ := r.last.arrival d f r.active.opt wl (r.sub m)
  refine ⟨w,m,g,r.moved (r.sub m) out,W,b,hw,z,?_,?_⟩
  · exact disjoint_left.mpr fun _ j k => disjoint_left.mp r.active.opt.1.1 (r.sub m)
      (r.active.piece.sub ((b.eq r.piece j k) ▸ hw))
  intro u hu ends pu touch
  have final := ((last.freeze d f hu ends pu).2 W touch).mp b
  exact disjoint_left.mp r.active.opt.1.1 (r.sub m) (final.sub hw)

/-- At an earlier cut a component meeting both twins might still
feed D. In that case a retained vertex departs with p in its critical
witness, W survives that step, and W is broken before the last drop. -/
theorem Trace.timing {i j : V} (r : Trace G J R C p) (b : Trace G J R C i) (a : Trace G J R C j)
    (o : OddCycleOn G C) (e : G.Adj p i) (g : G.Adj p j)
    (dis : Disjoint (anchors G b.D b.t ∩ r.S) (anchors G a.D a.t ∩ r.S))
    (bw : Touch G W b.t) (aw : Touch G W a.t) (start : Piece G r.L W)
    (meet : ¬ Disjoint W r.D) :
    let V₀ := (anchors G b.D b.t ∩ r.S) ∪ (anchors G a.D a.t ∩ r.S)
    ∃ z : Trace G J R C p, z.A = r.A ∧ z.B = r.B ∧ z.D = r.D ∧ z.t = r.t ∧
      z.Final ∧ ¬ Piece G z.L W ∧
      ∃ K H y T q, Run G (C.erase p) r.I r.L K H ∧ V₀ ⊆ K ∧ y ∈ V₀ ∧
        (∃ S ⊆ K, Crit G 3 S ∧ High G S y ∧ p ∈ S) ∧
        Active G K H y T ∧ ¬ Touch G (C.erase p) y ∧ q ∈ T ∧ Disjoint T W ∧
        Piece G H W ∧ Piece G (turn H y q) W ∧
        Run G (C.erase p) (enter K y q) (turn H y q) z.I z.L := by
  intro V₀
  obtain ⟨z,za,zb,zd,zt,pre,last⟩ := r.recut d f
  change z.Final at last
  have broken : ¬ Piece G z.L W := by
    intro piece
    have fr := last.freeze d f b.twin.1 (b.ends o) ((b.twin.2.2 p z.root).mpr e)
    have fin := (fr.2 W bw).mp piece
    obtain ⟨w,hw,wd⟩ := not_disjoint_iff.mp meet
    rw [← zd] at wd
    exact disjoint_left.mp z.active.opt.1.1 (z.sub wd) (fin.sub hw)
  exact ⟨z,za,zb,zd,zt,last,broken,r.critical_departure d f b a o e g dis bw aw start pre broken⟩

end BK9.Six
