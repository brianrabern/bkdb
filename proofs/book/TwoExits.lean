import FourCut
import PaletteDeletion
import NoBridge
import K6Free.Colouring

/-! # Two edges left after deleting a vertex of a 5-critical graph

A four-cut with a repeated endpoint determines its monochromatic shore.
The palette product forces degree five and excludes contacts with
the replacement at both ends of each crossing edge.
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
    (dis : Disjoint A B) (right : B.Nonempty)
    (cut : crossing K A B = 2) (small : degIn K B w ≤ 2) (cap : degIn K A w + degIn K B w = 5) :
    Split K A B w := by
  have out : w ∉ A ∪ B := cov ▸ notMem_erase w T
  have wa := fun (i : w ∈ A) => out (mem_union_left _ i)
  have wb := fun (i : w ∈ B) => out (mem_union_right _ i)
  have full : T = insert w A ∪ B := by rw [insert_union, ← cov, insert_erase wt]
  have sep := disjoint_insert_left.mpr ⟨wb,dis⟩
  obtain ⟨two,mono,rain⟩ := force h full wa sep right cut small
  exact ⟨by omega,two,mono,rain⟩

theorem rigid (h : CriticalOn K T) (cov : T.erase w = A ∪ B) (wt : w ∈ T)
    (dis : Disjoint A B) (left : A.Nonempty) (right : B.Nonempty)
    (cut : crossing K A B = 2) (cap : degIn K T w ≤ 5) :
    degIn K T w = 5 ∧ (Split K A B w ∨ Split K B A w) := by
  have eq : degIn K T w = degIn K A w + degIn K B w := by
    rw [← degIn_union dis,← cov]
    have e := K6Free.degIn_insert_of_notMem (G := K) (x := w) (notMem_erase w T)
    rw [insert_erase wt] at e
    simpa using e
  have charge := (Palette.small_cut (n := 3) h.crit wt cov dis left right (by omega)).1
  have full : degIn K T w = 5 := by omega
  by_cases small : degIn K B w ≤ 2
  · have s := orient h cov wt dis right cut small (by omega)
    exact ⟨full,.inl s⟩
  have s := orient h (cov.trans (union_comm ..)) wt dis.symm left
    ((crossing_comm ..).trans cut) (by omega) (by omega)
  exact ⟨full,.inr s⟩

/-- In particular deleting a low leaves a 3-edge-connected graph. -/
theorem low (h : CriticalOn K T) (cov : T.erase w = A ∪ B) (wt : w ∈ T)
    (dis : Disjoint A B) (left : A.Nonempty) (right : B.Nonempty)
    (four : degIn K T w = 4) : 3 ≤ crossing K A B := by
  exact Palette.low_deletion (n := 3) h.crit wt cov dis left right four.le

/-- No exit is incident to a neighbour of w on either side. -/
theorem avoids (h : CriticalOn K T) (cov : T.erase w = A ∪ B) (wt : w ∈ T)
    (dis : Disjoint A B) (left : A.Nonempty) (right : B.Nonempty)
    (cut : crossing K A B = 2) (cap : degIn K T w ≤ 5)
    {u v : V} (ua : u ∈ A) (vb : v ∈ B) (uv : K.Adj u v) :
    ¬ K.Adj w u ∧ ¬ K.Adj w v := by
  obtain ⟨cost,avoid⟩ := Palette.small_cut (n := 3) h.crit wt cov dis left right (by omega)
  exact avoid (by omega) u ua v vb uv

end TwoExits
#print axioms TwoExits.rigid
#print axioms TwoExits.low
#print axioms TwoExits.avoids
end ThreeEdges
