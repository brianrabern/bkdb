import BitDefect

/-! # Counting triangles that meet both degree classes -/

namespace ThreeEdges.Bits
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static ThreeEdges.Fours ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S D : Finset V}
local notation "H" => hi G S
local notation "L" => lo G S

/-- Lows on triangles with two highs. Each such low has just two high
neighbours in the situation of the theorem. -/
noncomputable def mixed (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) :=
  D.filter fun i => ∃ x ∈ anchors G (hi G S) i, ∃ y ∈ anchors G (hi G S) i, G.Adj x y

/-- Triangles with two lows in the low triangle D. -/
def wedges (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) :=
  ∑ x ∈ hi G S, (degIn G D x).choose 2

theorem price (comp : Component G L D) (size : D.card = 3) (cl : CliqueOn G D) :
    deficit G S (fun _ => 1) D ≤ 2 * (mixed G S D).card + wedges G S D := by
  classical
  let A := mixed G S D
  let w := weight G S (fun _ => 1) D
  have pay (x) (a : x ∈ H) :
      degIn G D x ≤ w x + degIn G A x + (degIn G D x).choose 2 := by
    have le : degIn G D x ≤ 3 :=
      (card_le_card (show anchors G D x ⊆ D from filter_subset ..)).trans size.le
    by_cases full : degIn G D x = 3
    · rw [full]; exact Nat.le_add_left ..
    by_cases none : degIn G D x = 0
    · omega
    have pos : 0 < degIn G D x := by omega
    have step : 1 ≤ w x + degIn G A x := by
      by_cases hit : 0 < degIn G A x
      · omega
      obtain ⟨i,b,e⟩ := degIn_pos_iff.mp pos
      have clean (y) (u : y ∈ anchors G H i) (z) (v : z ∈ anchors G H i) (adj : G.Adj y z) : False :=
        hit (degIn_pos_iff.mpr ⟨i,mem_filter.mpr ⟨b,y,u,z,v,adj⟩,e⟩)
      have ex : ∃ j ∈ D, x ∉ anchors G H j := by
        by_contra! no
        have sub : D ⊆ anchors G D x :=
          fun j m => mem_anchors.mpr ⟨m,(mem_anchors.mp (no j m)).2.symm⟩
        have : D.card ≤ degIn G D x := card_le_card sub
        omega
      obtain ⟨j,d,n⟩ := ex
      have hx : x ∈ anchors G H i := mem_anchors.mpr ⟨a,e.symm⟩
      have ok : x ∈ offers G H D := mem_filter.mpr
        ⟨mem_filter.mpr ⟨a,pos⟩,i,b,j,d,hx,n,clean x hx⟩
      unfold w weight
      rw [ite_eq_left ok,min_eq_left (show 1 ≤ degIn G D x from pos)]
      exact Nat.le_add_right ..
    rcases (show degIn G D x = 1 ∨ degIn G D x = 2 by omega) with r|r
    · rw [r]; omega
    rw [r,Nat.choose_self]
    omega
  have cross (i) (a : i ∈ D) : degIn G H i = 2 := by
    have h := part (G := G) (S := S) i
    rw [← comp.degree a,(mem_filter.mp (comp.sub a)).2] at h
    have := cl.degIn_add_one a
    omega
  have tally := sum_le_sum pay
  rw [sum_add_distrib,sum_add_distrib,← crossing,← crossing,crossing_comm G D,
    crossing_comm G A,crossing,crossing,sum_congr rfl cross,
    sum_congr (s₁ := A) rfl (fun i a => cross i (mem_filter.mp a).1),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,size] at tally
  change 3 * 2 ≤ (∑ x ∈ H, w x) + A.card * 2 + wedges G S D at tally
  change 6 - (∑ x ∈ H, w x) ≤ 2 * A.card + wedges G S D
  omega

/-- If both classes consist of triangles and there are a triangles
with one low and b with two lows, then 2a + b ≥ 6. -/
theorem mixed_triangles [Fintype V] (m : Core G S) (tri : ∀ x ∈ H, degIn G H x = 2)
    (low : ∀ D, Component G L D → D.card = 3 ∧ CliqueOn G D) :
    6 ≤ 2 * (∑ t : Row G L, (mixed G S t.val).card) + ∑ t : Row G L, wedges G S t.val := by
  have h := six_missing m tri (fun D d => clique_two_conn (low D d).2)
    (fun _ => 1) (by intros; decide)
  rw [mul_sum,← sum_add_distrib]
  exact h.trans (sum_le_sum (fun t _ => price t.property (low _ t.property).1 (low _ t.property).2))

end ThreeEdges.Bits
