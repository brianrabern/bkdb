import FourCut
import NoBridge
import K6Free.Colouring

/-! # Two edges left after deleting a vertex of a 5-critical graph

A four-cut with a repeated endpoint determines its monochromatic shore.
If both cuts were tight, the same two edges would have to be monochromatic
and rainbow on the same side.
-/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type*} [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
    {A B T : Finset V} {w : V}

namespace TwoExits

/-- Orient the two-cut with two contacts on the B side. -/
structure Split (K : SimpleGraph V) [DecidableRel K.Adj] (A B : Finset V) (w : V) : Prop where
  three : degIn K A w = 3
  two : degIn K B w = 2
  mono : MonoEnds K (insert w A) B
  rain : RainbowEnds K B (insert w A)

private theorem force (h : CriticalOn K T) (cov : T = insert w A ∪ B)
    (out : w ∉ A) (dis : Disjoint (insert w A) B) (pos : B.Nonempty)
    (cut : crossing K A B = 2) (small : degIn K B w ≤ 2) :
    degIn K B w = 2 ∧ MonoEnds K (insert w A) B ∧ RainbowEnds K B (insert w A) := by
  have eq : crossing K (insert w A) B = degIn K B w + 2 := by
    rw [crossing_comm] at cut ⊢
    unfold crossing at *
    rw [sum_insert out,cut]
  have lo := h.cut_lower cov dis (insert_nonempty ..) pos
  have two : degIn K B w = 2 := by omega
  refine ⟨two,?_⟩
  rcases h.four_cut cov (by omega) dis (insert_nonempty ..) pos with ok | ⟨_,rain⟩
  · exact ok
  obtain ⟨c,hc⟩ := h.colour_shore cov dis pos
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < (anchors K B w).card by change 1 < degIn K B w; omega)
  have edge {z} (hz : z ∈ anchors K B w) : (w,z) ∈ cutEdges K (insert w A) B :=
    mem_cutEdges.mpr ⟨mem_insert_self ..,mem_anchors.mp hz⟩
  exact (ne (congrArg Prod.snd (rain c hc (edge hu) (edge hv) rfl))).elim

private theorem orient (h : CriticalOn K T) (cov : T.erase w = A ∪ B) (wt : w ∈ T)
    (dis : Disjoint A B) (left : A.Nonempty) (right : B.Nonempty)
    (cut : crossing K A B = 2) (small : degIn K B w ≤ 2) (cap : degIn K A w + degIn K B w ≤ 5) :
    Split K A B w := by
  have out : w ∉ A ∪ B := cov ▸ notMem_erase w T
  have wa := fun (i : w ∈ A) => out (mem_union_left _ i)
  have wb := fun (i : w ∈ B) => out (mem_union_right _ i)
  have full : T = insert w A ∪ B := by rw [insert_union, ← cov, insert_erase wt]
  have flip : T = insert w B ∪ A := by rw [insert_union,union_comm, ← cov, insert_erase wt]
  have sep := disjoint_insert_left.mpr ⟨wb,dis⟩
  obtain ⟨two,mono,rain⟩ := force h full wa sep right cut small
  refine ⟨?_,two,mono,rain⟩
  by_contra ne
  obtain ⟨_,_,other⟩ := force h flip wb (disjoint_insert_left.mpr ⟨wa,dis.symm⟩)
    left ((crossing_comm ..).trans cut) (by omega)
  obtain ⟨c,hc⟩ := h.colour_shore full sep right
  obtain ⟨e,he,f,hf,diff⟩ := one_lt_card.mp
    (show 1 < (cutEdges K A B).card by rw [card_cutEdges,cut]; decide)
  have l {i} (hi : i ∈ cutEdges K A B) : i ∈ cutEdges K (insert w A) B :=
    mem_cutEdges.mpr ⟨mem_insert_of_mem (mem_cutEdges.mp hi).1,(mem_cutEdges.mp hi).2⟩
  have r {i} (hi : i ∈ cutEdges K A B) : i ∈ cutEdges K A (insert w B) :=
    mem_cutEdges.mpr ⟨(mem_cutEdges.mp hi).1,mem_insert_of_mem (mem_cutEdges.mp hi).2.1,
      (mem_cutEdges.mp hi).2.2⟩
  exact diff (other c (hc.restrict (subset_insert ..) (fun _ _ _ _ e => e))
    (r he) (r hf) (mono c hc e (l he) f (l hf)))

theorem rigid (h : CriticalOn K T) (cov : T.erase w = A ∪ B) (wt : w ∈ T)
    (dis : Disjoint A B) (left : A.Nonempty) (right : B.Nonempty)
    (cut : crossing K A B = 2) (cap : degIn K T w ≤ 5) :
    degIn K T w = 5 ∧ (Split K A B w ∨ Split K B A w) := by
  have eq : degIn K T w = degIn K A w + degIn K B w := by
    rw [← degIn_union dis,← cov]
    have e := K6Free.degIn_insert_of_notMem (G := K) (x := w) (notMem_erase w T)
    rw [insert_erase wt] at e
    simpa using e
  by_cases small : degIn K B w ≤ 2
  · have s := orient h cov wt dis left right cut small (by omega)
    exact ⟨by rw [eq,s.three,s.two],.inl s⟩
  have s := orient h (cov.trans (union_comm ..)) wt dis.symm right left
    ((crossing_comm ..).trans cut) (by omega) (by omega)
  exact ⟨by rw [eq,s.three,s.two],.inr s⟩

/-- In particular deleting a low leaves a 3-edge-connected graph. -/
theorem low (h : CriticalOn K T) (cov : T.erase w = A ∪ B) (wt : w ∈ T)
    (dis : Disjoint A B) (left : A.Nonempty) (right : B.Nonempty)
    (four : degIn K T w = 4) : 3 ≤ crossing K A B := by
  have cap : degIn K T w ≤ 5 := by omega
  have lo := h.erase_cut wt cap cov dis left right
  by_contra! small
  have := (rigid h cov wt dis left right (by omega) cap).1
  omega


/-- No exit is incident to a neighbour of w on either side. -/
theorem Split.avoids (s : Split K A B w) {u v : V} (ua : u ∈ A) (vb : v ∈ B)
    (uv : K.Adj u v) (wa : w ∉ A) (ca : ∃ c, FourOn K (insert w A) c)
    (cb : ∃ c, FourOn K B c) : ¬ K.Adj w u ∧ ¬ K.Adj w v := by
  obtain ⟨c,hc⟩ := ca
  obtain ⟨d,hd⟩ := cb
  have wi := mem_insert_self w A
  have ui : u ∈ insert w A := mem_insert_of_mem ua
  constructor
  · intro e
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (anchors K B w).card by
      change 0 < degIn K B w; rw [s.two]; decide)
    exact hc.valid w wi u ui e (s.mono c hc (w,t) (mem_cutEdges.mpr ⟨wi,mem_anchors.mp ht⟩)
      (u,v) (mem_cutEdges.mpr ⟨ui,vb,uv⟩))
  intro e
  have eq : (v,w) = (v,u) := s.rain d hd (mem_cutEdges.mpr ⟨vb,wi,e.symm⟩)
    (mem_cutEdges.mpr ⟨vb,ui,uv.symm⟩) rfl
  have wu : w = u := congrArg Prod.snd eq
  exact wa (wu.symm ▸ ua)

theorem avoids (h : CriticalOn K T) (cov : T.erase w = A ∪ B) (wt : w ∈ T)
    (dis : Disjoint A B) (left : A.Nonempty) (right : B.Nonempty)
    (cut : crossing K A B = 2) (cap : degIn K T w ≤ 5)
    {u v : V} (ua : u ∈ A) (vb : v ∈ B) (uv : K.Adj u v) :
    ¬ K.Adj w u ∧ ¬ K.Adj w v := by
  have out : w ∉ A ∪ B := cov ▸ notMem_erase w T
  have wa := fun (i : w ∈ A) => out (mem_union_left _ i)
  have wb := fun (i : w ∈ B) => out (mem_union_right _ i)
  have full : T = insert w A ∪ B := by rw [insert_union, ← cov, insert_erase wt]
  have flip : T = insert w B ∪ A := by rw [insert_union,union_comm, ← cov, insert_erase wt]
  rcases (rigid h cov wt dis left right cut cap).2 with s | s
  · have sep := disjoint_insert_left.mpr ⟨wb,dis⟩
    exact s.avoids ua vb uv wa (h.colour_shore full sep right)
      (h.colour_shore (full.trans (union_comm ..)) sep.symm (insert_nonempty ..))
  have sep := disjoint_insert_left.mpr ⟨wa,dis.symm⟩
  exact (s.avoids vb ua uv.symm wb (h.colour_shore flip sep left)
    (h.colour_shore (flip.trans (union_comm ..)) sep.symm (insert_nonempty ..))).symm

end TwoExits
#print axioms TwoExits.rigid
#print axioms TwoExits.low
#print axioms TwoExits.avoids
end ThreeEdges
