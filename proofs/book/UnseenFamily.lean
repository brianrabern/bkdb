import UnseenCut

/-! # The same releases must cover every row and every old witness -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

def Demand (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (C : Finset V) (i : V) (n : ℕ) :=
  ∃ (t : Sides V) (J : SimpleGraph V) (_ : DecidableRel J.Adj) (T : Finset V),
    P.Entry G r K s b (Seen G (s b)) C i t J T ∧ Price J T n

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)

include m sel sink

/-- Even if we specify the exact support for each spare, the
disagreements among those supports alone must pay the full sum. -/
theorem family_growth {H : V → Prop} {E : Finset V} (sub : Q ⊆ E)
    (area : Region G (s b) H C) (L : V → Finset V) (n : V → ℕ)
    (h : ∀ i ∈ Q, ∃ (t : Sides V) (J : SimpleGraph V) (_ : DecidableRel J.Adj),
      P.Entry G r K s b H C i t J (L i) ∧ Price J (L i) (n i)) :
    ∑ i ∈ Q, n i ≤ (settled G s b H C L E Q).card := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert i Q fresh ih =>
    obtain ⟨t,J,_,e,c⟩ := h i (mem_insert_self ..)
    have early := (insert_subset_iff.mp sub).2
    have prev := ih early fun v k => h v (mem_insert_of_mem k)
    have chosen (v) (k : v ∈ Q) : P.Chosen G r K s b H C L v := by
      obtain ⟨u,F,_,g,_⟩ := h v (mem_insert_of_mem k)
      exact ⟨u,F,g⟩
    have step := e.growth m sel sink early rfl chosen area fresh c
    rw [sum_insert fresh]
    omega

/-- Any one return can be placed last, so it need never supply
a missing neighbour to the count. -/
theorem last_free {H : V → Prop} (area : Region G (s b) H C) (L : V → Finset V) (n : V → ℕ)
    (h : ∀ i ∈ Q, ∃ (t : Sides V) (J : SimpleGraph V) (_ : DecidableRel J.Adj),
      P.Entry G r K s b H C i t J (L i) ∧ Price J (L i) (n i)) (k : i ∈ Q) :
    ∑ j ∈ Q, n j ≤ (settled G s b H C L (Q.erase i) Q).card := by
  have prev := family_growth (Q := Q.erase i) m sel sink Subset.rfl area L n
    (fun j l => h j (mem_of_mem_erase l))
  have chosen (j) (l : j ∈ Q.erase i) : P.Chosen G r K s b H C L j := by
    obtain ⟨u,F,_,g,_⟩ := h j (mem_of_mem_erase l)
    exact ⟨u,F,g⟩
  obtain ⟨t,J,_,e,c⟩ := h i k
  have step := e.growth m sel sink Subset.rfl rfl chosen area (notMem_erase i Q) c
  rw [insert_erase k] at step
  have := sum_erase_add Q n k
  omega

theorem family_budget (area : Region G (s b) (Seen G (s b)) C) (n : V → ℕ)
    (h : ∀ i ∈ Q, P.Demand G r K s b C i (n i)) :
    ∑ i ∈ Q, n i ≤ (bank G s b C).card := by
  classical
  have existsT (i) (k : i ∈ Q) :
      ∃ (T : Finset V) (t : Sides V) (J : SimpleGraph V) (_ : DecidableRel J.Adj),
        P.Entry G r K s b (Seen G (s b)) C i t J T ∧ Price J T (n i) := by
    obtain ⟨t,J,d,T,e,c⟩ := h i k
    exact ⟨T,t,J,d,e,c⟩
  choose! L p using existsT
  exact (family_growth m sel sink Subset.rfl area L n p).trans
    (card_le_card ((filter_subset ..).trans (filter_subset ..)))

omit sel sink in
/-- Two disjoint unseen regions cannot even have a common release
on their boundaries. A seen release can miss just one side neighbour. -/
theorem banks_disjoint (cur : (P.chosen G r).current K s)
    (c : Region G (s b) (Seen G (s b)) C) (d : Region G (s b) (Seen G (s b)) D) (dis : Disjoint C D) :
    Disjoint (bank G s b C) (bank G s b D) := by
  refine disjoint_left.mpr ?_
  intro v l h
  obtain ⟨a,x,k,p⟩ := mem_filter.mp l
  obtain ⟨_,y,j,q⟩ := mem_filter.mp h
  obtain ⟨vs,n⟩ := mem_sdiff.mp a
  have sep := disjoint_left.mp dis
  by_cases t : Seen G (s b) v
  · obtain ⟨J,T,f,o⟩ := t
    obtain ⟨xs,u⟩ := mem_filter.mp (c.sub k)
    obtain ⟨ys,w⟩ := mem_filter.mp (d.sub j)
    have eq := only_missing m cur f o n xs (fun z => u ⟨J,T,f,z⟩) p ys
      (fun z => w ⟨J,T,f,z⟩) q
    exact sep k (eq.symm ▸ j)
  have vu : v ∈ unseen G (s b) := mem_filter.mpr ⟨vs,t⟩
  exact sep (c.closed _ k _ vu p.symm) (d.closed _ j _ vu q.symm)

omit sel sink in
/-- No source counted here can be high in any current witness. -/
theorem bank_low (cur : (P.chosen G r).current K s) (c : Region G (s b) (Seen G (s b)) C)
    (k : v ∈ bank G s b C) (f : Witness G (s b) J T) (vt : v ∈ T) :
    degIn J T v = 4 := by
  obtain ⟨_,z,l,e⟩ := mem_filter.mp k
  obtain ⟨zs,no⟩ := mem_filter.mp (c.sub l)
  have lo := f.critical.min_degree vt
  by_contra ne
  have sat := (f.saturated (cur.1.1.1 b).1 (m.degree_le _) vt (by omega)).2.2.1
  exact no ⟨J,T,f,(mem_anchors.mp (sat.ge (mem_anchors.mpr ⟨zs,e⟩))).1⟩

/-- A spare that enters several components pays in each. -/
theorem component_budget (cur : (P.chosen G r).current K s)
    (L : Finset (Finset V)) (comp : ∀ C ∈ L, Component G (unseen G (s b)) C)
    (q : Finset V → Finset V) (n : Finset V → V → ℕ)
    (h : ∀ C ∈ L, ∀ i ∈ q C, P.Demand G r K s b C i (n C i)) :
    ∑ C ∈ L, ∑ i ∈ q C, n C i ≤ (bank G s b (unseen G (s b))).card := by
  classical
  have area (C) (k : C ∈ L) : Region G (s b) (Seen G (s b)) C := ⟨(comp _ k).sub,(comp _ k).closed⟩
  have dis : Set.PairwiseDisjoint (↑L : Set (Finset V)) (bank G s b) := by
    intro C k D l ne
    exact banks_disjoint m cur (area C k) (area D l)
      (disjoint_left.mpr fun _ x y => ne ((comp C k).unique (comp D l) x y))
  apply (sum_le_sum fun C k => family_budget m sel sink (area C k) (n C) (h C k)).trans
  rw [← card_biUnion dis]
  apply card_le_card
  intro v k
  obtain ⟨C,l,t⟩ := mem_biUnion.mp k
  obtain ⟨a,z,w,e⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨a,z,(comp C l).sub w,e⟩

#print axioms family_budget
#print axioms component_budget
end ThreeEdges.Support.Policy
