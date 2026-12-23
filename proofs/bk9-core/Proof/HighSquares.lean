import TerminalClique
import OreProjection

/-! # The high four-cycle condition in XII §4

The edge-child induction needs only that every induced four-cycle of highs
meets some four-clique. The stronger information on protected labels is used
for the actual witness and after each terminal reduction.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {a b x y : V}

def HighAt (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :=
  v ∈ S ∧ degIn G S v = 5

structure HighSquare (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (a b x y : V) :
    Prop where
  ha : HighAt G S a
  hb : HighAt G S b
  hx : HighAt G S x
  hy : HighAt G S y
  ab : a ≠ b
  xy : x ≠ y
  missing₁ : ¬ G.Adj a b
  missing₂ : ¬ G.Adj x y
  ax : G.Adj a x
  ay : G.Adj a y
  bx : G.Adj b x
  by' : G.Adj b y

def SquareCovered (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∀ a b x y, HighSquare G S a b x y →
    ∃ Q ⊆ S, Q.card = 4 ∧ CliqueOn G Q ∧ (a ∈ Q ∨ b ∈ Q ∨ x ∈ Q ∨ y ∈ Q)

/-- The labels of the witness which contain a high. -/
structure HighLabels (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) : Prop where
  fours : ∀ Q ∈ P, Q ⊆ S ∧ Q.card = 4 ∧ CliqueOn G Q
  disjoint : ∀ Q ∈ P, ∀ R ∈ P, Q ≠ R → Disjoint Q R
  single : ∀ Q ∈ P, ∃ x ∈ Q, HighAt G S x ∧ ∀ y ∈ Q, HighAt G S y → y = x
  outside : ∀ a b x, HighAt G S a → HighAt G S b → HighAt G S x →
    (∀ Q ∈ P, a ∉ Q) → (∀ Q ∈ P, b ∉ Q) → (∀ Q ∈ P, x ∉ Q) →
    a ≠ b → G.Adj a x → G.Adj b x → G.Adj a b

omit [DecidableEq V] in
theorem HighLabels.covered {P : Finset (Finset V)} (h : HighLabels G S P) : SquareCovered G S := by
  intro a b x y sq
  by_contra miss
  have none (Q) (hq : Q ∈ P) : ¬ (a ∈ Q ∨ b ∈ Q ∨ x ∈ Q ∨ y ∈ Q) := by
    obtain ⟨sub,size,cl⟩ := h.fours _ hq
    exact fun meet => miss ⟨Q,sub,size,cl,meet⟩
  exact sq.missing₁ (h.outside a b x sq.ha sq.hb sq.hx
    (fun Q hq ha => none Q hq (.inl ha))
    (fun Q hq hb => none Q hq (.inr (.inl hb)))
    (fun Q hq hx => none Q hq (.inr (.inr (.inl hx)))) sq.ab sq.ax sq.bx)

omit [DecidableEq V] in
theorem zero_budget_iff : budget G S = 0 ↔ ∀ v ∈ S, degIn G S v ≤ 5 := by
  simp [budget,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),Nat.sub_eq_zero_iff_le]

namespace OreJoin
variable {F K : SimpleGraph V} {A B Q : Finset V} (j : OreJoin G S F A K B x y)
include j

omit [DecidableRel G.Adj] in
theorem edge_sub : A ⊆ S := j.support.symm ▸ subset_union_left

omit [DecidableRel G.Adj] in
theorem edge_adj {v w : V} (hv : v ∈ A) (hw : w ∈ A)
    (vx : v ≠ x) (vy : v ≠ y) : G.Adj v w ↔ F.Adj v w := by
  rw [j.edge_child _ hv _ hw]
  simp [vx,vy]

theorem four_edge_sub (cx : degIn G B x = 2) (cy : degIn G B y = 2)
    (sub : Q ⊆ S) (size : Q.card = 4) (cl : CliqueOn G Q) {u : V} (hu : u ∈ Q)
    (ua : u ∈ A) : Q ⊆ A := by
  by_contra other
  have supp := j.split_support sub cl other
  have pair : u = x ∨ u = y :=
    (supp u hu).imp_right fun t => t.resolve_right (Finset.disjoint_left.mp j.disjoint ua)
  have inc : Q.erase u ⊆ anchors G B u := by
    intro v hv
    obtain ⟨n,mem⟩ := mem_erase.mp hv
    have e := cl _ hu _ mem n.symm
    refine mem_anchors.mpr ⟨?_,e⟩
    rcases supp v mem with rfl | rfl | vb
    · rcases pair with rfl | rfl
      · exact (n rfl).elim
      · exact (j.missing e.symm).elim
    · rcases pair with rfl | rfl
      · exact (j.missing e).elim
      · exact (n rfl).elim
    · exact vb
  have bound : (Q.erase u).card ≤ degIn G B u := card_le_card inc
  rw [card_erase_of_mem hu, size] at bound
  rcases pair with rfl | rfl <;> omega

variable [DecidableRel F.Adj]

theorem transfer_high (fx : degIn F A x = 4) (fy : degIn F A y = 4)
    {u : V} (hu : HighAt F A u) : HighAt G S u ∧ u ≠ x ∧ u ≠ y := by
  have ux : u ≠ x := fun eq => by have := hu.2; rw [eq,fx] at this; contradiction
  have uy : u ≠ y := fun eq => by have := hu.2; rw [eq,fy] at this; contradiction
  exact ⟨⟨j.edge_sub hu.1,(j.deg_edge_interior hu.1 ux uy).trans hu.2⟩,ux,uy⟩

theorem covered_edge (fx : degIn F A x = 4) (fy : degIn F A y = 4)
    (cx : degIn G B x = 2) (cy : degIn G B y = 2) (cov : SquareCovered G S) :
    SquareCovered F A := by
  intro a b u v sq
  have adj {i k : V} (hi : HighAt F A i) (hk : HighAt F A k) : G.Adj i k ↔ F.Adj i k :=
    j.edge_adj hi.1 hk.1 (j.transfer_high fx fy hi).2.1 (j.transfer_high fx fy hi).2.2
  have high {i : V} (hi : HighAt F A i) := (j.transfer_high fx fy hi).1
  obtain ⟨Q,sub,size,cl,meet⟩ := cov a b u v
    ⟨high sq.ha,high sq.hb,high sq.hx,high sq.hy,sq.ab,sq.xy,
      mt (adj sq.ha sq.hb).mp sq.missing₁,mt (adj sq.hx sq.hy).mp sq.missing₂,
      (adj sq.ha sq.hx).mpr sq.ax,(adj sq.ha sq.hy).mpr sq.ay,
      (adj sq.hb sq.hx).mpr sq.bx,(adj sq.hb sq.hy).mpr sq.by'⟩
  have inc : Q ⊆ A := by
    rcases meet with m | m | m | m
    · exact j.four_edge_sub cx cy sub size cl m sq.ha.1
    · exact j.four_edge_sub cx cy sub size cl m sq.hb.1
    · exact j.four_edge_sub cx cy sub size cl m sq.hx.1
    · exact j.four_edge_sub cx cy sub size cl m sq.hy.1
  exact ⟨Q,inc,size,j.edge_projection cl inc,meet⟩

end OreJoin
end BK9.V3
