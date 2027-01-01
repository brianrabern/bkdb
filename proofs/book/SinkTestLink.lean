import SinkTestShore

/-! # The two sources lie in the same exterior component of every escaping witness -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}
variable {A B S T R : Finset V} {a : ℕ} {i j u : V}
variable {K : V → Finset V} {W : Finset V} {J : SimpleGraph V}

theorem RowFrame.meets [Fintype V] (p : RowFrame G D Q Y)
    (wit : Witness G B J W) (sub : W ⊆ Y)
    (col : FourOn G (((Y \ Q) \ attached G D Q) \ S) d)
    (small : ∀ v ∈ S, degIn G ((Y \ Q) \ attached G D Q) v ≤ 3) :
    ∃ v ∈ Q, v ∈ W := by
  classical
  let E := (Y \ Q) \ attached G D Q
  have full : ColOn G E 4 := by
    by_contra no
    obtain ⟨T,inc,F,h,crit,_⟩ := exists_criticalOn no
    have t : Witness G E F T := ⟨inc,h,crit⟩
    have l : T ⊆ E \ S := fun v k => mem_sdiff.mpr ⟨inc k,fun r =>
      (show ¬ (4 : ℕ) ≤ 3 by decide) (((t.lower k).trans (degIn_mono inc v)).trans (small v r))⟩
    exact crit.bad (colOn_of_subgraph ⟨d,col.bound,col.valid⟩ l (fun _ _ _ _ e => h e))
  obtain ⟨f,g,l⟩ := full
  obtain ⟨e,m,_⟩ := p.extend (c := f) ⟨g,l⟩
  by_contra! away
  have inc : W ⊆ Y \ Q := fun v k => mem_sdiff.mpr ⟨sub k,fun r => away v r k⟩
  exact wit.critical.bad (colOn_of_subgraph ⟨e,m.bound,m.valid⟩ inc (fun _ _ _ _ a => wit.edges a))

namespace FourTests
local notation "E" => ((Y \ Q) \ attached G D Q)
local notation "M" => (testSet Q K)
variable (p : FourTests G D Q Y c K)
    (cap : ∀ v ∈ ((Y \ Q) \ attached G D Q), degIn G (Y \ Q) v ≤ 5)
include p cap

theorem linked [Fintype V] (wit : Witness G B J W) (sub : W ⊆ Y) (miss : ¬ Q ⊆ W)
    (xe : x ∈ E) (ye : y ∈ E) (lo : degIn G E x ≤ 3) (hi : degIn G E y ≤ 3)
    (col : FourOn G (E \ {x,y}) d)
    (ok : ∀ v ∈ attached G D Q, ∀ z ∈ E \ {x,y}, G.Adj v z → c v ≠ d z) :
    Q ⊆ M x ∪ M y ∧ x ∈ W ∧ y ∈ W ∧ Reach J (W ∩ E) x y := by
  classical
  have hit : Q ⊆ M x ∪ M y := by simpa only [biUnion_insert,singleton_biUnion] using p.hit col ok
  obtain ⟨a,b,_⟩ := p.halves cap hit xe ye lo hi
  obtain ⟨q,kq,out⟩ := not_subset.mp miss
  obtain ⟨u,k,h⟩ := p.frame.meets wit sub col (by
    intro v l
    simp only [mem_insert,mem_singleton] at l
    rcases l with rfl|rfl
    · exact lo
    exact hi)
  obtain ⟨cn,inc,all⟩ := p.frame.shore wit sub kq out k h
  let R := W \ (W ∩ (Q ∪ attached G D Q))
  have one (v) (k : v ∈ E) (f : degIn G E v ≤ 3) (two : (M v).card = 2) : v ∈ R := by
    obtain ⟨i,g,n⟩ := exists_mem_ne (show 1 < (M v).card by omega) q
    exact all i (mem_filter.mp g).1 n v k (by rw [p.one_each cap k f two g]; decide)
  have ax := one x xe lo a
  have ay := one y ye hi b
  exact ⟨hit,(mem_sdiff.mp ax).1,(mem_sdiff.mp ay).1,
    Reach.mono (cn x ax y ay) (subset_inter sdiff_subset inc)⟩

end FourTests
end ThreeEdges.Support.Policy
