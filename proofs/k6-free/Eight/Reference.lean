import Eight.Partition

/-! # Tracking a four-clique through the terminal component
Adapted from BK9.Reference. The forbidden K₅ prevents any change of mark.
-/
open Finset Relation
open BK9.K6Free (markSet markSet_subset self_mem_markSet Witness exists_terminal)
namespace BK9.Eight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `y` is high in the state `(J, R)`. -/
def High (G : SimpleGraph V) [DecidableRel G.Adj] (U J R : Finset V) (y : V) : Prop :=
  y ∈ J ∧ Optimal G U y (J.erase y) R

/-- One step: a high `y` becomes the hole and a permitted `p` of its mark departs into `J`. -/
def Step (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (s s' : Finset V × Finset V) : Prop :=
  ∃ y p, High G U s.1 s.2 y ∧ Permitted G U (markSet G s.2 y) p ∧
    s'.1 = insert p (s.1.erase y) ∧ s'.2 = (insert y s.2).erase p

variable [Fintype V] {U : Finset V}

/-- After a step the departed vertex is high in the new state. -/
theorem Step.high (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8) (hK : G.CliqueFree 5)
    {J R : Finset V} {y p : V} (hy : High G U J R y) (hp : p ∈ markSet G R y) :
    High G U (insert p (J.erase y)) ((insert y R).erase p) p := by
  refine ⟨mem_insert_self _ _, ?_⟩
  have hpn : p ∉ J.erase y := by
    intro h
    rcases mem_insert.mp (markSet_subset hp) with rfl | h'
    · exact (mem_erase.mp h).1 rfl
    · exact disjoint_left.mp hy.2.1.2.2.1 h h'
  rw [erase_insert hpn]
  exact hy.2.move_in_mark hU hΔ hK hp

/-- The triangle left after a departure from a mark, as tracked data. -/
theorem tracked_of_mark (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8) (hK : G.CliqueFree 5)
    {A R : Finset V} {y p : V} (ho : Optimal G U y A R)
    (_hp : Permitted G U (markSet G R y) p) :
    (markSet G R y).erase p ⊆ (insert y R).erase p ∧
      ∀ q ∈ (markSet G R y).erase p, ∀ x ∈ (insert y R).erase p, G.Adj q x →
        x ∈ (markSet G R y).erase p := by
  refine ⟨erase_subset_erase p markSet_subset, fun q hq x hx hqx => ?_⟩
  exact mem_erase.mpr ⟨(mem_erase.mp hx).1,
    ho.mark_closed hU hΔ hK (mem_erase.mp hq).2 (mem_erase.mp hx).2 hqx⟩

/-- In a state with a high, the elements of `highs G J` are exactly the vertices that are `High`. -/
theorem mem_highs_iff_high (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8) (hK : G.CliqueFree 5)
    {J R : Finset V} {h v : V} (hh : High G U J R h) : v ∈ highs G J ↔ High G U J R v := by
  have hJ : insert h (J.erase h) = J := insert_erase hh.1
  rw [mem_highs]
  constructor
  · rintro ⟨hvJ, hvc, hv6⟩
    refine ⟨hvJ, ?_⟩
    have := hh.2.of_high hU hΔ hK (v := v) (by rw [hJ]; exact hvJ) (by rw [hJ]; exact hvc)
      (by rw [hJ]; exact hv6)
    rwa [hJ] at this
  · rintro ⟨hvJ, hvo⟩
    refine ⟨hvJ, hvo.1.2.2.2.1, ?_⟩
    rw [← K6Free.degIn_erase_self]
    exact (hvo.hole_degrees hU hΔ hK).1

/-- States reachable from a state with a high have a high. -/
theorem exists_high_of_reach (hU : Crit G 7 U) (hΔ : ∀ v, G.degree v ≤ 8) (hK : G.CliqueFree 5)
    {s s' : Finset V × Finset V} (hs : ∃ y, High G U s.1 s.2 y)
    (hw : ReflTransGen (Step G U) s s') : ∃ y, High G U s'.1 s'.2 y := by
  induction hw with
  | refl => exact hs
  | tail _ hstep _ =>
    obtain ⟨y, p, hy, hp, hJ, hR⟩ := hstep
    exact ⟨p, hJ ▸ hR ▸ Step.high hU hΔ hK hy hp.1⟩

abbrev State (V : Type*) := Finset V × Finset V

structure Setup (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Prop where
  crit : Crit G 7 U
  deg : ∀ v, G.degree v ≤ 8
  free : G.CliqueFree 5

def Tri (G : SimpleGraph V) (C R : Finset V) : Prop :=
  C ⊆ R ∧ C.card = 3 ∧ G.IsClique (C : Set V) ∧ ∀ q ∈ C, ∀ x ∈ R, G.Adj q x → x ∈ C

omit [Fintype V] [DecidableRel G.Adj] in
theorem Tri.eq {C D R : Finset V} (t : Tri G C R) (d : Tri G D R) {v : V}
    (hc : v ∈ C) (hd : v ∈ D) : C = D := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [t.2.1,d.2.1])
  by_cases e : v = x
  · exact e ▸ hd
  exact d.2.2.2 v hd x (t.1 hx) (t.2.2.1 hc hx e)

def Slot (G : SimpleGraph V) (U Q : Finset V) (s : State V) : Prop :=
  ∃ p ∈ s.1, Permitted G U Q p ∧ Tri G (Q.erase p) s.2

variable {s t : State V} {Q : Finset V} {x p : V}
variable (h : Setup G U)
include h

theorem mark_tri (hx : High G U s.1 s.2 x) :
    Tri G ((markSet G s.2 x).erase x) s.2 := by
  have m := (hx.2.mark_clique h.crit h.deg h.free).1
  refine ⟨?_,by rw [card_erase_of_mem self_mem_markSet,m.2],fun _ ha _ hb =>
    m.1 (mem_erase.mp ha).2 (mem_erase.mp hb).2,?_⟩
  · intro u hu
    exact (mem_insert.mp (markSet_subset (mem_erase.mp hu).2)).resolve_left (mem_erase.mp hu).1
  · intro u hu v hv e
    exact mem_erase.mpr ⟨fun eq => hx.2.1.notMem_right (eq ▸ hv),
      hx.2.mark_closed h.crit h.deg h.free (mem_erase.mp hu).2 (mem_insert_of_mem hv) e⟩

def move (s : State V) (x p : V) := (insert p (s.1.erase x), (insert x s.2).erase p)

theorem slot_start (hx : High G U s.1 s.2 x) (hp : Permitted G U (markSet G s.2 x) p) :
    Slot G U (markSet G s.2 x) (move s x p) := by
  have m := (hx.2.mark_clique h.crit h.deg h.free).1
  obtain ⟨sub,cl⟩ := tracked_of_mark h.crit h.deg h.free hx.2 hp
  exact ⟨p,mem_insert_self _ _,hp,sub,by rw [card_erase_of_mem hp.1,m.2],
    fun _ ha _ hb => m.1 (mem_erase.mp ha).2 (mem_erase.mp hb).2,cl⟩

theorem slot_step (cl : G.IsNClique 4 Q) (old : Slot G U Q s) (st : Step G U s t) :
    Slot G U Q t := by
  obtain ⟨p,hp,perm,T⟩ := old
  obtain ⟨y,q,hy,hq,e,f⟩ := st
  have et : t = move s y q := Prod.ext e f
  subst t
  have D := mark_tri h (s := s) hy
  by_cases touch : ∃ u ∈ Q.erase p, G.Adj y u
  · obtain ⟨u,hu,adj⟩ := touch
    have eq := T.eq D hu (mem_erase.mpr ⟨adj.ne.symm,mem_insert_of_mem
      (mem_anchors.mpr ⟨T.1 hu,adj⟩)⟩)
    have id : y = p := by
      by_contra ne
      have out : y ∉ Q := fun hyQ => hy.2.1.notMem_right (T.1 (mem_erase.mpr ⟨ne,hyQ⟩))
      have ad : ∀ v ∈ Q, v ≠ p → G.Adj y v := by
        intro v hv n
        have m : v ∈ Q.erase p := mem_erase.mpr ⟨n,hv⟩
        rw [eq] at m
        exact (mem_anchors.mp ((mem_insert.mp (mem_erase.mp m).2).resolve_left
          (mem_erase.mp m).1)).2
      by_cases yp : G.Adj y p
      · apply h.free (insert y Q)
        refine ⟨?_,by rw [card_insert_of_notMem out,cl.2]⟩
        have all : ∀ v ∈ Q, G.Adj y v := by
          intro v hv; by_cases n : v = p
          · rwa [n]
          exact ad v hv n
        intro a ha b hb ab
        rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
        · exact (ab rfl).elim
        · exact all b hb'
        · exact (all a ha').symm
        · exact cl.1 ha' hb' ab
      exact perm.2 ⟨y,hy.2.1.1,out,yp,ad⟩
    subst y
    have eqQ : Q = markSet G s.2 p := by
      simpa only [insert_erase perm.1,insert_erase self_mem_markSet] using congrArg (insert p) eq
    rw [eqQ]
    exact slot_start h hy hq
  push Not at touch
  have py : p ≠ y := by
    intro e
    subst y
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Q.erase p).card by rw [T.2.1]; decide)
    exact touch z hz (cl.1 perm.1 (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm)
  have out : q ∉ Q.erase p := by
    intro u
    rcases mem_insert.mp hq.1 with rfl|u'
    · exact hy.2.1.notMem_right (T.1 u)
    exact touch q u (mem_anchors.mp u').2
  refine ⟨p,mem_insert_of_mem (mem_erase.mpr ⟨py,hp⟩),perm,?_,T.2.1,T.2.2.1,?_⟩
  · intro v hv
    exact mem_erase.mpr ⟨fun e => out (e ▸ hv),mem_insert_of_mem (T.1 hv)⟩
  · intro v hv a ha va
    rcases mem_insert.mp (mem_erase.mp ha).2 with rfl|ha
    · exact (touch v hv va.symm).elim
    exact T.2.2.2 v hv a ha va

end BK9.Eight
