import ColourMinimum

/-! # An essential vertex whose edges are all used, possibly by different witnesses -/
namespace ThreeEdges.OneBlank
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static GallaiForest
open ThreeEdges.Support.Policy
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {X Y U D S W A B Q T : Finset V} {x y u v z : V}

section

noncomputable def used (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V :=
  U.filter fun z => ∃ (L : SimpleGraph V) (T : Finset V), Witness G U L T ∧
    v ∈ T ∧ z ∈ T ∧ L.Adj v z

omit [DecidableRel G.Adj] in
theorem used_edges (j : Witness G U J W) (i : v ∈ W) :
    anchors J W v ⊆ used G U v := by
  intro z l
  obtain ⟨k,e⟩ := mem_anchors.mp l
  exact mem_filter.mpr ⟨j.sub k,J,W,j,i,k,e⟩

theorem used_sub (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) :
    used G U v ⊆ anchors G U v := by
  intro z k
  obtain ⟨l,_,_,j,_,_,e⟩ := mem_filter.mp k
  exact mem_anchors.mpr ⟨l,j.edges e⟩

end

omit [Fintype V] [DecidableRel G.Adj] in
theorem here (p : Pair G X Y x) : x ∈ places G (insert x X) :=
  mem_filter.mpr ⟨mem_insert_self ..,by rw [erase_insert p.off]; exact p.left⟩

/- If no possible blank has five used edges, the whole critical
witness is a five-clique of possible blanks. -/
omit [DecidableRel G.Adj] in
theorem four_used (bad : ¬ ColOn G U 4) (i : x ∈ places G U)
    (small : ∀ v ∈ places G U, (used G U v).card ≤ 4) :
    G.IsNClique 5 (places G U) := by
  obtain ⟨W,s,J,l,c,_⟩ := exists_criticalOn bad
  let := Classical.decRel J.Adj
  have j : Witness G U J W := ⟨s,l,c⟩
  have all := places_sub c.bad l s
  have step (v) (a : v ∈ places G U) (z) (k : z ∈ W) (e : J.Adj v z) :
      z ∈ places G U := by
    refine mem_filter.mpr ⟨s k,?_⟩
    by_contra n
    obtain ⟨T,t,F,h,d,_⟩ := exists_criticalOn n
    let := Classical.decRel F.Adj
    have sub := t.trans (erase_subset ..)
    have r : Witness G U F T := ⟨sub,h,d⟩
    have vt := places_sub d.bad h sub a
    have eq := eq_of_subset_of_card_le (used_edges r vt)
      ((small v a).trans (d.min_degree vt))
    have zk : z ∈ T := (mem_anchors.mp (eq.ge
      (used_edges j (all a) (mem_anchors.mpr ⟨k,e⟩)))).1
    exact notMem_erase z U (t zk)
  have eq : places G U = W := by
    refine Subset.antisymm all ?_
    intro v k
    have path := c.crit.connOn _ (all i) _ k
    clear k
    induction path with
    | refl => exact i
    | tail _ e ih => exact step _ ih _ e.2 e.1
  have cap (v) (k : v ∈ W) : degIn J W v ≤ 4 :=
    (card_le_card (used_edges j k)).trans (small v (eq.ge k))
  have five := c.crit.clique_of_degIn_le (by decide) cap
  rw [eq]
  exact ⟨fun _ a _ b n => l (five.1 a b n),five.2⟩

def ClosedFive (G : SimpleGraph V) (U Q : Finset V) :=
  G.IsNClique 5 Q ∧ Q ⊆ U ∧ ∀ v ∈ Q, ∀ z ∈ U, G.Adj v z → z ∈ Q

theorem Best.four_side (p : Best G X Y x) (m : Reverse.Minimum G)
    (four : degIn G X x = 4) : ClosedFive G (insert x X) (places G (insert x X)) := by
  have cap (v) (k : v ∈ places G (insert x X)) :=
    (p.compare k).1.trans four.le
  have f := four_used (p.bad m) (here p.toPair) fun v k =>
    (card_le_card (used_sub G _ _)).trans (cap v k)
  have sub : places G (insert x X) ⊆ insert x X := filter_subset ..
  refine ⟨f,sub,?_⟩
  intro v k z l e
  have cl : CliqueOn G (places G (insert x X)) := fun _ a _ b n => f.1 a b n
  have eq := cl.degIn_add_one k
  rw [f.2] at eq
  have a := eq_of_subset_of_card_le (filter_subset_filter (G.Adj v) sub)
    ((cap v k).trans (show 4 ≤ degIn G (places G (insert x X)) v by omega))
  exact (mem_anchors.mp (a.ge (mem_anchors.mpr ⟨l,e⟩))).1

theorem Best.swing (p : Best G X Y x) (m : Reverse.Minimum G)
    (four : degIn G X x = 4) (i : v ∈ places G (insert x X)) :
    Best G ((insert x X).erase v) Y v := by
  obtain ⟨f,sub,_⟩ := p.four_side m four
  have cl : CliqueOn G (places G (insert x X)) := fun _ a _ b n => f.1 a b n
  have a := cl.degIn_add_one i
  rw [f.2] at a
  exact (p.compare i).2 (le_trans (by omega : degIn G X x ≤ degIn G (places G (insert x X)) v)
    (degIn_mono sub _))

end ThreeEdges.OneBlank
