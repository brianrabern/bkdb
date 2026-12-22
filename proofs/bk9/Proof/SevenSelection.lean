import OfferGraph

/-! # XI §3. One simultaneous choice of seven inputs and cycle positions -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q T F : Finset V} {P : Finset (Finset V)} {x y v w a : V}

structure Allocation (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (F C : Finset V) (x y : V)
    (B : Finset V → Finset V) (i : Finset V → V) : Prop extends Reservation G S P F C x y where
  valid : ∀ T, ∀ v ∈ B T, Component G (ungrouped S P) T ∧ v ∈ touching G (highs G S) T
  count : ∀ T, Component G (ungrouped S P) T → (B T).card = if T = C then 2 else 3
  dis : Pairwise fun T R => Disjoint (B T) (B R)
  miss : x ∉ B C
  supply : ∀ Q ∈ sevens P, i Q ∈ eightHighs G S P ∧ i Q ∉ F ∧
    ∃ v ∈ Q ∩ lowPart G 4 S, (exterior G P).Adj v (i Q)
  inj : Set.InjOn i ↑(sevens P)
  unused : ∀ Q ∈ sevens P, ∀ T, i Q ∉ B T

theorem Reservation.allocate (m : Reservation G S P F C x y) :
    ∃ B i, Allocation G S P F C x y B i := by
  classical
  let R := Finset V ⊕ ↑(sevens P)
  let good (T) := Component G (ungrouped S P) T
  let rows : R → Finset V := Sum.elim (fun T => if good T then T else ∅)
    (fun Q => Q.val ∩ lowPart G 4 S)
  let d : R → ℕ := Sum.elim (fun T => if good T then if T = C then 2 else 3 else 0) (fun _ => 1)
  have inside (r) : rows r ⊆ lowPart G 4 S := by
    cases r with
    | inl T =>
      change (if good T then T else ∅) ⊆ _
      split
      · exact (m.whole ‹good T›).sub
      exact empty_subset _
    | inr Q => exact inter_subset_right
  have inl (T v) (h : v ∈ rows (.inl T)) : good T ∧ v ∈ T := by
    by_cases p : good T <;> simp [rows,p] at h ⊢; exact h
  have apart (T) (Q : ↑(sevens P)) : Disjoint (rows (.inl T)) (rows (.inr Q)) := by
    apply Finset.disjoint_left.mpr
    intro v hv k
    obtain ⟨p,vt⟩ := inl T v hv
    exact ungrouped_out (p.sub vt) (mem_filter.mp Q.property).1 (mem_inter.mp k).1
  have dis : Pairwise fun a b => Disjoint (rows a) (rows b) := by
    intro a b ne
    rcases a with T | Q <;> rcases b with U | W
    · apply Finset.disjoint_left.mpr
      intro v hv k
      obtain ⟨p,vt⟩ := inl T v hv
      obtain ⟨q,vu⟩ := inl U v k
      exact ne (congrArg Sum.inl (p.unique q vt vu))
    · exact apart T W
    · exact (apart U Q).symm
    exact Disjoint.mono inter_subset_left inter_subset_left
      (m.disjoint _ (mem_filter.mp Q.property).1 _ (mem_filter.mp W.property).1
        (fun eq => ne (congrArg Sum.inr (Subtype.ext eq))))
  have enough (r) : 2 * d r ≤ crossing (offers G P F C x) (highs G S) (rows r) := by
    cases r with
    | inl T =>
      by_cases p : good T
      · simpa [d,rows,p] using m.cycle_input p
      simp [d,p]
    | inr Q => exact m.seven_input Q.property
  obtain ⟨A,hit,sep⟩ := select_extra d inside dis (fun v hi => m.capacity hi) enough
  let B (T : Finset V) := A (.inl T)
  have take (Q : Finset V) : ∃ u, ∀ h : Q ∈ sevens P, u ∈ A (.inr ⟨Q,h⟩) := by
    by_cases h : Q ∈ sevens P
    · obtain ⟨u,k⟩ := card_pos.mp (show 0 < (A (.inr ⟨Q,h⟩)).card by rw [(hit _).1];exact Nat.one_pos)
      exact ⟨u,fun _ => k⟩
    exact ⟨x,fun k => (h k).elim⟩
  choose i hi using take
  refine ⟨B,i,m,?_,?_,?_,?_,?_,?_,?_⟩
  · intro T v hv
    obtain ⟨vh,z,hz,e⟩ := mem_touching.mp ((hit (.inl T)).2 hv)
    obtain ⟨p,zt⟩ := inl T z hz
    exact ⟨p,mem_touching.mpr ⟨vh,z,zt,e.1.1⟩⟩
  · intro T p
    rw [show B T = A (.inl T) from rfl,(hit _).1]
    exact ite_eq_left (show good T from p)
  · intro T U ne
    exact sep (fun eq => ne (Sum.inl.inj eq))
  · intro hx
    obtain ⟨_,z,hz,e⟩ := mem_touching.mp ((hit (.inl C)).2 hx)
    exact e.2.2.2.1 rfl (inl C z hz).2
  · intro Q q
    obtain ⟨high,z,hz,e⟩ := mem_touching.mp ((hit (.inr ⟨Q,q⟩)).2 (hi Q q))
    have no : i Q ∉ F := by
      intro f
      have eq := m.group_eq (mem_filter.mp q).1 (mem_inter.mp hz).1
      have zq : z ∈ Q := (mem_inter.mp hz).1
      rw [← eq,e.2.1 f] at zq
      exact notMem_empty _ zq
    exact ⟨(m.seven_or_eight high).resolve_left (fun h => no (m.forbidden h)),no,z,hz,e.1.symm⟩
  · intro Q q W r eq
    by_contra ne
    have diff : (Sum.inr ⟨Q,q⟩ : R) ≠ .inr ⟨W,r⟩ := fun e => ne (congrArg Subtype.val (Sum.inr.inj e))
    exact disjoint_left.mp (sep diff) (hi _ q) (eq.symm ▸ hi _ r)
  intro Q q T ht
  exact disjoint_left.mp (sep (show (Sum.inr ⟨Q,q⟩ : R) ≠ .inl T by simp)) (hi _ q) ht

end BK9.V3.Static
