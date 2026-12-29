import BitMixed
import BitDrain

/-! # Ordinary double contacts alone cannot obstruct colouring -/
namespace ThreeEdges.Bits
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static ThreeEdges.Fours ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S D : Finset V}
local notation "H" => hi G S
local notation "L" => lo G S

/-- If a port misses a row but is unusable then every row it meets is mixed. -/
theorem all_mixed {x : V} (a : x ∈ H) (miss : degIn G D x < D.card)
    (bad : x ∉ offers G H D) : degIn G D x ≤ degIn G (mixed G S D) x := by
  classical
  have ex : ∃ j ∈ D, x ∉ anchors G H j := by
    by_contra! no
    have sub : D ⊆ anchors G D x :=
      fun j m => mem_anchors.mpr ⟨m,(mem_anchors.mp (no j m)).2.symm⟩
    exact miss.not_ge (card_le_card sub)
  obtain ⟨j,d,n⟩ := ex
  apply card_le_card
  intro i b
  obtain ⟨u,e⟩ := mem_anchors.mp b
  have hx : x ∈ anchors G H i := mem_anchors.mpr ⟨a,e.symm⟩
  refine mem_anchors.mpr ⟨mem_filter.mpr ⟨u,x,hx,?_⟩,e⟩
  by_contra! clean
  exact bad (mem_filter.mpr
    ⟨mem_filter.mpr ⟨a,degIn_pos_iff.mpr ⟨i,u,e⟩⟩,i,u,j,d,hx,n,clean⟩)

def stars (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) :=
  ((hi G S).filter fun x => degIn G D x = 3).card

theorem loss_bound (comp : Component G L D) (size : D.card = 3) (cl : CliqueOn G D) :
    lost G H D ≤ 6 * ((mixed G S D).card + stars G S D) := by
  classical
  let A := mixed G S D
  have pay (x) (a : x ∈ H) :
      (if x ∈ offers G H D then 0 else fee (degIn G D x)) ≤
        3 * degIn G A x + (if degIn G D x = 3 then 6 else 0) := by
    by_cases ok : x ∈ offers G H D
    · simp [ok]
    rw [ite_eq_right ok]
    by_cases full : degIn G D x = 3
    · simp [full,fee]
    have le : degIn G D x ≤ D.card :=
      card_le_card (show anchors G D x ⊆ D from filter_subset ..)
    have h : degIn G D x ≤ degIn G A x := all_mixed a (by omega) ok
    unfold fee
    split <;> omega
  have cross (i) (a : i ∈ A) : degIn G H i = 2 := by
    have b := (mem_filter.mp a).1
    have h := part (G := G) (S := S) i
    rw [← comp.degree b,(mem_filter.mp (comp.sub b)).2] at h
    have := cl.degIn_add_one b
    omega
  have tally := sum_le_sum pay
  rw [sum_add_distrib,← mul_sum,← crossing,crossing_comm,crossing,sum_congr rfl cross,
    ← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at tally
  change lost G H D ≤ 3 * (A.card * 2) + stars G S D * 6 at tally
  change lost G H D ≤ 6 * (A.card + stars G S D)
  omega

/-- A critical graph needs at least two exceptions even if all three vertices
of every high triangle have repeated contacts. -/
theorem two_exceptions [Fintype V] (m : Core G S) (tri : ∀ x ∈ H, degIn G H x = 2)
    (low : ∀ D, Component G L D → D.card = 3 ∧ CliqueOn G D) :
    2 ≤ ∑ t : Row G L, ((mixed G S t.val).card + stars G S t.val) := by
  classical
  by_contra! few
  have total := sum_le_sum (s := univ) (fun (t : Row G L) _ =>
    loss_bound t.property (low _ t.property).1 (low _ t.property).2)
  rw [← mul_sum] at total
  have small : ∑ d : Row G L, lost G H d.val ≤ 11 := by omega
  apply m.crit.bad
  refine colour_contacts (show lo G S ⊆ lo G S from Subset.rfl) (fun x a => (tri x a).le)
    (fun x a y b z d => m.cluster x y z (high m a) (high m b) (high m d)) ?_ ?_ small
  · intro x a
    have h := part (G := G) (S := S) x
    rw [tri x a,(high m a).2] at h
    omega
  intro D h
  obtain ⟨size,cl⟩ := low D h
  refine .inr (fun i a => ?_)
  have := cl.degIn_add_one a
  omega

end ThreeEdges.Bits
