import CriticalCut
import K6Free.Colouring

/-! # At the first return

Only the old shore A must be colourable. The returning witness K can omit
arbitrary host edges. In particular we never assume that K is induced.
-/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj] {A T W L D : Finset V} {x : V}

/-- A is the old witness minus x, W the current ordinary set, T the
returning witness, L the vertices with one spare incidence. -/
structure Return (G K : SimpleGraph V) [DecidableRel G.Adj]
    (A T W L : Finset V) (x : V) : Prop where
  critical : CriticalOn K T
  host : K ≤ G
  stays : A ⊆ W
  inside : T ⊆ W
  meets : (A ∩ T).Nonempty
  left : x ∉ A
  capacity : ∀ v ∈ A ∩ T,
    degIn G W v ≤ degIn G (insert x A) v + if v ∈ L then 1 else 0

namespace Return
variable (r : Return G K A T W L x)
include r

/-- A vertex pays for each crossing edge either by slack or by losing x. -/
theorem row {v : V} (hv : v ∈ A ∩ T) :
    degIn K (T \ (A ∩ T)) v ≤ (if v ∈ L then 1 else 0) +
      if G.Adj x v then 1 else 0 := by
  have sub : anchors K (T \ (A ∩ T)) v ⊆ anchors G (W \ A) v := by
    intro u hu
    obtain ⟨hu,e⟩ := mem_anchors.mp hu
    obtain ⟨ht,out⟩ := mem_sdiff.mp hu
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨r.inside ht,fun h => out (mem_inter.mpr ⟨h,ht⟩)⟩,
      r.host e⟩
  have le : degIn K (T \ (A ∩ T)) v ≤ degIn G (W \ A) v := card_le_card sub
  have cap := r.capacity v hv
  rw [K6Free.degIn_insert_of_notMem r.left,
    ← union_sdiff_of_subset r.stays, degIn_union disjoint_sdiff] at cap
  simp only [G.adj_comm v x] at cap
  omega

/-- Every excluded neighbour costs one of the departing high's five edges.
This is (2) combined with the four-shift lemma for the critical cut. -/
theorem budget (col : ColOn G A 4)
    (near : D ⊆ anchors G A x) (absent : Disjoint D T) :
    4 + D.card ≤ L.card + degIn G A x := by
  have proper : A ∩ T ⊂ T := by
    refine ⟨inter_subset_right,fun h => r.critical.bad ?_⟩
    exact colOn_of_subgraph col (h.trans inter_subset_left) (fun _ _ _ _ e => r.host e)
  have cut := r.critical.cut_sdiff proper r.meets
  rw [crossing_comm] at cut
  have sum := cut.trans (sum_le_sum (fun _ hv => r.row hv))
  rw [sum_add_distrib, ← card_filter, ← card_filter] at sum
  have slack := card_le_card (show (A ∩ T).filter (· ∈ L) ⊆ L from
    fun _ h => (mem_filter.mp h).2)
  have sub : (A ∩ T).filter (fun i => G.Adj x i) ∪ D ⊆ anchors G A x :=
    union_subset (filter_subset_filter _ inter_subset_left) near
  have dis : Disjoint ((A ∩ T).filter (fun i => G.Adj x i)) D :=
    absent.symm.mono_left ((filter_subset ..).trans inter_subset_right)
  have paid := card_le_card sub
  rw [card_union_of_disjoint dis] at paid
  unfold degIn
  omega

/-- A small returning shore need not be colourable. If it has just two
possible vertices, even two outward edges per vertex do not suffice. -/
theorem tiny (size : (A ∩ T).card ≤ 2) : False := by
  obtain ⟨v,hv⟩ := r.meets
  have lower := r.critical.min_degree (mem_inter.mp hv).2
  have inner := degIn_card (G := K) hv
  have outer := r.row hv
  have split := degIn_union (G := K) (disjoint_sdiff (s := A ∩ T) (t := T)) v
  rw [union_sdiff_of_subset inter_subset_right] at split
  split_ifs at outer <;> omega

end Return
#print axioms Return.budget
#print axioms Return.tiny
end ThreeEdges
