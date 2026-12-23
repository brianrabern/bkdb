import SmallColour

/-! # XI §2. Minimal static obstruction and terminal triangles with two seven tips -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q C A B : Finset V} {P : Finset (Finset V)} {x y v u : V}

structure Minimum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) : Prop extends Static G S P where
  smaller : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) (B : Finset (Finset V)),
    A.card < S.card → ¬ Static H A B

theorem minimum (m : Static G S P) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (A : Finset V) (B : Finset (Finset V)),
      Minimum H A B := by
  classical
  let W (n : ℕ) := ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj) (A : Finset V)
    (B : Finset (Finset V)), Static J A B ∧ A.card = n
  have h : ∃ n, W n := ⟨_,G,_,S,P,m,rfl⟩
  obtain ⟨H,d,A,B,k,eq⟩ := Nat.find_spec h
  refine ⟨H,d,A,B,k,?_⟩
  intro J dj T Q less bad
  have := Nat.find_min' h (m := T.card) ⟨J,dj,T,Q,bad,rfl⟩
  omega

structure Terminal (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (C : Finset V) (x y : V) : Prop extends Static G S P where
  triangle : LowTriangle G S C x y
  free : C ⊆ ungrouped S P
  left : x ∈ sevenHighs G S P
  right : y ∈ sevenHighs G S P

/-- Surviving groups keep all vertices in R, provided that a high in R
is among them. This permits a tip to have other high mates. -/
def traces (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V))
    (R : Finset V) := (P.filter (fun Q => ∃ v ∈ Q ∩ R, v ∈ highs G S)).image (· ∩ R)

theorem trace_iff : A ∈ traces G S P B ↔ ∃ Q ∈ P, A = Q ∩ B ∧ ∃ v ∈ A, v ∈ highs G S := by
  constructor
  · intro h
    obtain ⟨Q,q,rfl⟩ := mem_image.mp h
    exact ⟨Q,(mem_filter.mp q).1,rfl,(mem_filter.mp q).2⟩
  rintro ⟨Q,q,rfl,h⟩
  exact mem_image.mpr ⟨Q,mem_filter.mpr ⟨q,h⟩,rfl⟩

theorem trace_sub (a : A ∈ traces G S P B) : A ⊆ B := by
  obtain ⟨_,_,rfl,_⟩ := trace_iff.mp a
  exact inter_subset_right

theorem trace_high (m : StaticCore G S P) (hi : v ∈ highs G S) (vb : v ∈ B) :
    group P v ∩ B ∈ traces G S P B :=
  trace_iff.mpr ⟨_,m.group_mem hi,rfl,v,mem_inter.mpr ⟨m.high_self hi,vb⟩,hi⟩

theorem trace_adj (m : StaticCore G S P) (hi : v ∈ highs G S) (vb : v ∈ B)
    (ub : u ∈ B) (uv : u ∈ group P v) : u ∈ group (traces G S P B) v :=
  mem_group.mpr ⟨_,trace_high m hi vb,mem_inter.mpr ⟨m.high_self hi,vb⟩,mem_inter.mpr ⟨uv,ub⟩⟩

namespace Terminal
variable (p : Terminal G S P C x y)
include p

theorem tip_all {a : V} (hi : a ∈ sevenHighs G S P) (hit : ∀ v ∈ C, G.Adj a v)
    (out : v ∈ LowTriangle.rest S C x y) (e : G.Adj a v) : v ∈ group P a := by
  obtain ⟨ah,three⟩ := mem_filter.mp hi
  have sub : C ⊆ anchors (exterior G P) S a := by
    intro z hz
    exact mem_anchors.mpr ⟨(mem_filter.mp (p.triangle.low hz)).1,
      hit _ hz,ungrouped_out (p.free hz) (p.group_mem ah)⟩
  have eq := eq_of_subset_of_card_le sub (by
    change degIn (exterior G P) S a ≤ _
    rw [p.exterior_degree ah,charge,ite_eq_left ah,three,p.triangle.size])
  by_contra no
  have k : v ∈ anchors (exterior G P) S a :=
    mem_anchors.mpr ⟨(mem_sdiff.mp out).1,e,no⟩
  rw [← eq] at k
  exact (mem_sdiff.mp out).2 (mem_insert_of_mem (mem_insert_of_mem k))

theorem from_tip (out : v ∈ LowTriangle.rest S C x y)
    (e : (LowTriangle.reduced G S C x y).Adj x v) : (group P v).card = 3 := by
  rcases ((p.triangle.reverse_join p.critical).split v out).mp e with k | k
  · rw [p.group_eq (p.group_mem (mem_filter.mp p.left).1)
      (p.tip_all p.left p.triangle.first out k)]
    exact (mem_filter.mp p.left).2
  rw [p.group_eq (p.group_mem (mem_filter.mp p.right).1)
    (p.tip_all p.right p.triangle.second out k)]
  exact (mem_filter.mp p.right).2

theorem trace_four (a : A ∈ traces G S P (LowTriangle.rest S C x y))
    (four : A.card = 4) : A ∈ P := by
  obtain ⟨Q,q,rfl,_⟩ := trace_iff.mp a
  have eq := eq_of_subset_of_card_le (inter_subset_left (s₁ := Q)
    (s₂ := LowTriangle.rest S C x y)) ((p.size _ q).trans four.ge)
  rw [eq]
  exact q

end Terminal
end BK9.V3.Static
