import PairRows
import ParityCircuit

/-! # A necessary binary dependence in the remaining cut problem

First discharge every component with a paired plan. On each other
component choose two interior rows of the same two-connected set.
For every such choice, some nonempty family sees every high clique
evenly. The choice may be changed simultaneously in every component.
-/
namespace ThreeEdges.Rotate
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Cut ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S L D : Finset V}

abbrev Rest (G : SimpleGraph V) [DecidableRel G.Adj] (S L : Finset V) :=
  {d : Row G L // ¬Plan G (S \ L) d.val}

def Pick (G : SimpleGraph V) [DecidableRel G.Adj] (H D R : Finset V) :=
  ∃ B ⊆ D, TwoConnOn G B ∧ ∃ i ∈ inside G D B, ∃ j ∈ inside G D B,
    R = diff (anchors G H i) (anchors G H j)

abbrev Planned (G : SimpleGraph V) [DecidableRel G.Adj] (S L : Finset V) :=
  {d : Row G L // Plan G (S \ L) d.val}

omit [Fintype V] in
theorem extend_picks (ls : L ⊆ lo G S)
    (cl : Cluster G (S \ L))
    (R : Rest G S L → Finset V)
    (pick : ∀ d, Pick G (S \ L) d.val.val (R d))
    (U : Planned G S L → Finset V) (h : ∀ t, Demand G S L t.val.val (U t))
    (c : V → Ink) (proper : Proper (S \ L) (box G (S \ L)) c)
    (odd : ∀ t, OddAt (U t) c) (more : ∀ j, OddAt (R j) c) : ColOn G S 4 := by
  classical
  let T := Planned G S L
  have valid (x) (a : x ∈ S \ L) (y) (p : y ∈ S \ L) (e : G.Adj x y) :
      num c x ≠ num c y := fun eq =>
    proper _ a _ p (box_of_adj cl a p e) e.ne (code.injective (Fin.ext eq))
  have finish : ListCol G L (residual G S L (num c)) := by
    apply list_components
    intro D d
    by_contra no
    by_cases m : Plan G (S \ L) D
    · let t : T := ⟨⟨D,d⟩,m⟩
      exact (h t).2.2.2 c proper no (odd t)
    let t : Rest G S L := ⟨⟨D,d⟩,m⟩
    obtain ⟨B,sub,conn,i,a,j,b,e⟩ := pick t
    obtain ⟨W,k⟩ := common ls d sub conn ⟨_,(mem_filter.mp a).1⟩ no
    have u := more t
    rw [e] at u
    exact cancel_pair ((k i a).1.trans (k j b).1.symm) (k i a).2 (k j b).2 u
  obtain ⟨f,hf,v⟩ := glue (fun x _ => mem_range.mpr (code (c x)).isLt) valid finish
  exact ⟨f,fun x a => mem_range.mp (hf _ a),v⟩

theorem mixed_plans (ls : L ⊆ lo G S) (cap : ∀ x ∈ S, degIn G S x ≤ 5)
    (cl : Cluster G (S \ L)) (col : ColOn G (S \ L) 4)
    (R : Rest G S L → Finset V)
    (pick : ∀ d, Pick G (S \ L) d.val.val (R d))
    (isol : Isolate (box G (S \ L)) R) : ColOn G S 4 := by
  classical
  let T := {d : Row G L // Plan G (S \ L) d.val}
  choose U h using (fun t : T => plan_demand ls t.val.property t.property)
  have load := four_requests (ls.trans low_sub) cap (r := fun t : T => t.val)
    Subtype.val_injective U (fun t => (h t).1) (fun t => (h t).2.2.1)
  obtain ⟨c,proper,odd,more⟩ := mixed (ready col)
    (U := U) (fun t => (h t).1.trans (filter_subset ..)) (fun t => (h t).2.1)
    (fun t => (h t).2.2.1) (fun i => (load i).trans (by decide)) isol
  exact extend_picks ls cl R pick U h c proper odd more

def Resists (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∀ R : Rest G S (lo G S) → Finset V,
    (∀ d, Pick G (hi G S) d.val.val (R d)) → Circuit (box G (hi G S)) R

theorem dependence (m : Core G S) (low : (lo G S).Nonempty) : Resists G S := by
  classical
  obtain ⟨x,h⟩ := low
  obtain ⟨f,b,p⟩ := m.crit.crit.2 x (low_sub h)
  have inc : hi G S ⊆ S.erase x := by
    intro y a
    obtain ⟨w,n⟩ := mem_sdiff.mp a
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,w⟩
  have col : ColOn G (hi G S) 4 :=
    ⟨f,fun _ a => b _ (inc a),fun _ a _ k => p _ (inc a) _ (inc k)⟩
  intro R pick
  apply circuit
  intro isol
  exact m.crit.bad (mixed_plans (L := lo G S) Subset.rfl m.degree
    (fun x a y k z t => m.cluster x y z (high m a) (high m k) (high m t)) col R pick isol)

/-- Conditional only. The two excess bounds have yet to be proved directly. -/
theorem book_of_dependence
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V), Core G S → 5 < S.card → FiveAcross G S → Resists G S → Bounds G S)
    (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k := by
  apply book_of_reduced _ k hk
  intro V ft eq G adj S m big five
  rcases (lo G S).eq_empty_or_nonempty with empty|pos
  · have e := m.crit.potential_low_high m.degree
    change potential G S = ((lo G S).card : ℤ) - _ at e
    rw [empty,card_empty] at e
    exact ⟨by omega,fun _ => by omega⟩
  exact h V G S m big five (dependence m pos)

end ThreeEdges.Rotate
