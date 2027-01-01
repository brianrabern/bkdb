import SinkKempe

/-! # One component moves all eight contacts or two move one per pair -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}
namespace RowFrame
variable {a b : ℕ} (p : RowFrame G D Q Y) (col : FourOn G (Y \ Q) c)
    (ha : a < 4) (hb : b < 4) (ne : a ≠ b)
local notation "E" => ((Y \ Q) \ attached G D Q)
local notation "M" => bichrome E c a b
include p col ha hb ne

theorem two_controls (xq : x ∈ Q)
    (mono : ∀ z ∈ Q.biUnion (anchors G D), c z = a) :
    ∃ L R, Component G M L ∧ Component G M R ∧
      ∀ y ∈ Q, ∃ u v, u ≠ v ∧ anchors G D y = {u,v} ∧
        ∀ T ⊆ M, Closed G M T → ∀ d, FourOn G (Y \ Q) d →
          (∀ w ∈ E, d w = exchangeOn T c a b w) →
          d u = (if L ⊆ T then b else a) ∧ d v = (if R ⊆ T then b else a) := by
  have follows' (y) (k : y ∈ Q) (u) (i : u ∈ anchors G D y) :=
    p.follows col ha hb ne (mem_biUnion.mpr ⟨y,k,i⟩) (mono _ (mem_biUnion.mpr ⟨y,k,i⟩))
  obtain ⟨z,w,_,pair⟩ := card_eq_two.mp (p.pair x xq)
  obtain ⟨L,l,fl⟩ := follows' x xq z (by simp [pair])
  obtain ⟨R,r,fr⟩ := follows' x xq w (by simp [pair])
  refine ⟨L,R,l,r,fun y yq => ?_⟩
  obtain ⟨u,v,n,h⟩ := card_eq_two.mp (p.pair y yq)
  obtain ⟨A,g,fa⟩ := follows' y yq u (by simp [h])
  obtain ⟨B,j,fb⟩ := follows' y yq v (by simp [h])
  have small : FourOn G E c :=
    ⟨fun _ k => col.bound _ (mem_sdiff.mp k).1,
      fun _ k _ i => col.valid _ (mem_sdiff.mp k).1 _ (mem_sdiff.mp i).1⟩
  have hit (C : Finset V) (cc : Component G M C) :
      (L = C ∨ R = C) ↔ (A = C ∨ B = C) := by
    obtain ⟨d,paint,off⟩ := p.extend (exchangeOn.valid small ha hb cc.sub cc.closed)
    have e := congrArg (fun t : Finset ℕ => b ∈ t) (p.pal _ paint x xq y yq)
    have test (S) (m : Component G M S) : (if S ⊆ C then b else a) = b ↔ S = C := by
      split_ifs with s
      · obtain ⟨i,k⟩ := m.nonempty
        simp [m.unique cc k (s k)]
      simp [ne,show S ≠ C from fun eq => s eq.le]
    simp only [pair,h,image_insert,image_singleton,mem_insert,mem_singleton,
      fl C cc.sub cc.closed _ paint off,fr C cc.sub cc.closed _ paint off,
      fa C cc.sub cc.closed _ paint off,fb C cc.sub cc.closed _ paint off] at e
    simp only [eq_comm (a := b),test _ l,test _ r,test _ g,test _ j] at e
    exact Iff.of_eq e
  have align : (L = A ∧ R = B) ∨ (L = B ∧ R = A) := by
    have e := (hit L l).mp (.inl rfl)
    have f := (hit R r).mp (.inr rfl)
    have s := (hit A g).mpr (.inl rfl)
    have t := (hit B j).mpr (.inr rfl)
    grind
  rcases align with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨u,v,n,h,fun _ i s _ t k => ⟨fa _ i s _ t k,fb _ i s _ t k⟩⟩
  exact ⟨v,u,n.symm,h.trans (pair_comm ..),fun _ i s _ t k => ⟨fb _ i s _ t k,fa _ i s _ t k⟩⟩

#print axioms two_controls
end RowFrame
end ThreeEdges.Support.Policy
