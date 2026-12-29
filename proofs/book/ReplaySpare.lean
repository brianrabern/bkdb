import TightContact

/-! # Replay a walk with a different spare -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p l : Sides V} {b : Bool}
    {x w q g i : V} {J : SimpleGraph V} [DecidableRel J.Adj]
    {W : Finset V} {K : Holds V}

omit [Fintype V] in
private theorem commute (gq : g ≠ q) (iw : i ≠ w) :
    exchange (exchange p b g i) b w q = exchange (exchange p b w q) b g i := by
  funext c
  ext j
  cases b <;> cases c <;> simp [exchange] <;> grind

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
include m sel sink

/-- A departure can be copied anywhere in the sink where its witness
is still present and its replacement still across. -/
theorem Departure.copy_move (d : P.Departure G r K p b g i J W)
    (next : (P.chosen G r).current K (exchange p b g i))
    (reach : ReflTransGen (P.Move G r K b) s p)
    (rival : ReflTransGen (P.Move G r K b) s l)
    (here : W ⊆ l b) (away : i ∉ l b) :
    P.Departure G r K l b g i J W ∧ (P.chosen G r).current K (exchange l b g i) := by
  classical
  have step : P.Move G r K b p (exchange p b g i) := ⟨J,_,W,g,i,d,rfl,next⟩
  have term : Sink (P.Move G r K b) p := fun _ k => (sink _ (reach.trans k)).trans reach
  obtain ⟨D,a⟩ := moved_domain sel m term (.single step) (d.source m).1
    (by simp [exchange,(mem_anchors.mp d.hit).2.ne])
  have tr : P.Trial G r K p b g i := ⟨d.cur,d.source m,d.movable,d.hit,next⟩
  have dom := (a.enlarge m sel tr (mem_singleton_self _)).along m sel ((sink _ reach).trans rival)
  have test := dom.trial m sel (mem_insert_of_mem (mem_singleton_self _)) (here d.mem)
    (mem_insert_self ..) (((dom.cur.1.1.1 b).2 i).resolve_left away)
  obtain ⟨j,rj,gj⟩ := d.mate
  have jl := here (d.all_contacts m rj.1 gj).1
  have fresh : Release G (l b) j := by
    by_contra no
    have same := (fixed_eq m sel sink rival).trans (fixed_eq m sel sink reach).symm
    exact (mem_filter.mp (same.le (mem_filter.mpr ⟨jl,no⟩))).2 rj
  exact ⟨⟨dom.cur,⟨here,d.witness.edges,d.witness.critical⟩,d.mem,d.high,test.movable,test.hit,
    ⟨j,fresh,gj⟩,d.safe⟩,test.next⟩

/-- Replay all the intervening moves. The two executions end in
positions differing only by the choice of spare. -/
theorem Offer.replay (o : P.Offer G r K s b w W)
    (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (other : P.Departure G r K s b x q J W)
    (after : (P.chosen G r).current K (exchange s b x q)) (diff : w ≠ q)
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t) :
    ReflTransGen (P.MoveAvoiding G r K b (W.erase x))
      (exchange s b x q) (exchange t b w q) := by
  have start : W.erase x ⊆ exchange s b x w b := by
    intro j hj
    simp [exchange,(mem_erase.mp hj).1,d.witness.sub (mem_of_mem_erase hj)]
  have full := protect m sel path start (d.enters m next).1 (o.two_stay m sel d)
  clear path
  suffices strong : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t ∧
      ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x q) (exchange t b w q)
    from strong.2
  induction full with
  | refl =>
    have eq : exchange (exchange s b x w) b w q = exchange s b x q := by
      funext c
      ext j
      have out := o.away
      have far := Finset.disjoint_left.mp (d.cur.1.1.1 b).1.disj (d.source m).1
      have ws := (mem_anchors.mp d.hit).1
      have xq := (mem_anchors.mp other.hit).2.ne
      by_cases h : c ≠ b
      · simp [exchange,h]
        grind
      · push Not at h
        simp [exchange,h]
        grind
    exact ⟨.refl,eq.symm ▸ ReflTransGen.refl⟩
  | @tail p l _ e ih =>
    obtain ⟨F,dec,Y,g,i,k,rfl,cur,apart⟩ := e
    obtain ⟨miss,dis⟩ := disjoint_insert_left.mp apart
    have path := ih.1.tail (show P.MoveAvoiding G r K b (W.erase x) p (exchange p b g i)
      from ⟨F,dec,Y,g,i,k,rfl,cur,dis⟩)
    obtain ⟨j,rj,xj⟩ := other.mate
    have parked {l} (pre : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) l) :=
      d.parked_until m sel next pre rj xj.ne.symm (other.all_contacts m rj.1 xj).1
        ((other.meets m sel rj xj.ne.symm).mp xj).symm other.outside diff.symm
    have iq : i ≠ q := fun eq => parked path (eq ▸ (k.enters m cur).1.1)
    have keep : Y ⊆ exchange p b w q b := by
      intro j jy
      simp [exchange,show j ≠ w from fun eq => miss (eq ▸ jy),k.witness.sub jy]
    obtain ⟨copy,legal⟩ := k.copy_move m sel sink cur (d.return_path next ih.1)
      (other.return_path after ih.2) keep (by simp [exchange,iq,k.outside])
    have gq : g ≠ q := fun eq => parked ih.1 (eq ▸ (k.source m).1)
    have iw : i ≠ w := fun eq => k.outside (eq.symm ▸ (d.still_out m sel next ih.1).2.1)
    rw [commute gq iw]
    exact ⟨path,ih.2.tail ⟨F,dec,Y,g,i,copy,rfl,legal,dis⟩⟩

#print axioms Offer.replay
end ThreeEdges.Support.Policy
