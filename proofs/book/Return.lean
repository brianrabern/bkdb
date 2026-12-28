import TwoExits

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

/-- Count the cut both before and after adjoining the replacement w.
With just two exits, w uses five edges and neither exit can come
from a neighbour of x or w. We bound the host degree only inside T. -/
theorem two_cuts {w : V} (col : ColOn G A 4) (outside : w ∉ A) (here : w ∈ W)
    (reverse : ∀ v ∈ A ∩ T, G.Adj x v → G.Adj w v)
    (few : degIn G A w ≤ 3) (cap : w ∈ T → degIn G T w ≤ 5) :
    3 ≤ ((A ∩ T) ∩ L).card ∨
      (w ∈ T ∧ degIn K T w = 5 ∧
        2 ≤ (((A ∩ T) ∩ L).filter fun v => ¬ G.Adj x v ∧ ¬ G.Adj w v).card) := by
  let S := A ∩ T
  let B := (T \ S).erase w
  have sub : S ⊆ T := inter_subset_right
  have off : w ∉ S := fun h => outside (mem_inter.mp h).1
  have pay (v) (hv : v ∈ S) : degIn K B v ≤ if v ∈ L then 1 else 0 := by
    have inc : anchors K B v ⊆ anchors G ((W \ A).erase w) v := by
      intro u hu
      obtain ⟨k,e⟩ := mem_anchors.mp hu
      obtain ⟨ne,g⟩ := mem_erase.mp k
      obtain ⟨ut,out⟩ := mem_sdiff.mp g
      exact mem_anchors.mpr ⟨mem_erase.mpr ⟨ne,mem_sdiff.mpr
        ⟨r.inside ut,fun h => out (mem_inter.mpr ⟨h,ut⟩)⟩⟩,r.host e⟩
    have le : degIn K B v ≤ degIn G ((W \ A).erase w) v := card_le_card inc
    have eq := K6Free.degIn_insert_of_notMem (G := G) (x := v) (notMem_erase w (W \ A))
    rw [insert_erase (mem_sdiff.mpr ⟨here,outside⟩)] at eq
    have h := r.capacity v hv
    rw [K6Free.degIn_insert_of_notMem r.left,← union_sdiff_of_subset r.stays,
      degIn_union disjoint_sdiff,eq] at h
    have imp : G.Adj v x → G.Adj v w := fun e => (reverse v hv e.symm).symm
    split_ifs at * <;> first | omega | tauto
  have cost : crossing K B S ≤ (S ∩ L).card := by
    have t := sum_le_sum pay
    rw [← card_filter,filter_mem_eq_inter] at t
    exact t
  by_cases many : 3 ≤ (S ∩ L).card
  · exact .inl many
  right
  have proper : S ⊂ T := by
    refine ⟨sub,fun h => r.critical.bad ?_⟩
    exact colOn_of_subgraph col (h.trans inter_subset_left) (fun _ _ _ _ e => r.host e)
  have left := r.critical.cut_sdiff proper r.meets
  rw [crossing_comm] at left
  by_cases wt : w ∈ T
  · have cov : T \ S = insert w B := (insert_erase (mem_sdiff.mpr ⟨wt,off⟩)).symm
    have all : T = S ∪ insert w B := by rw [← cov,union_sdiff_of_subset sub]
    have dis : Disjoint S (insert w B) := by rw [← cov]; exact disjoint_sdiff
    have degree : degIn K T w = degIn K S w + degIn K B w := by
      rw [all,degIn_union dis,K6Free.degIn_insert_of_notMem (show w ∉ B from notMem_erase w (T \ S))]
      simp
    have lt : degIn K S w ≤ 3 := le_trans (card_le_card (show anchors K S w ⊆ anchors G A w by
      intro u hu
      obtain ⟨k,e⟩ := mem_anchors.mp hu
      exact mem_anchors.mpr ⟨(mem_inter.mp k).1,r.host e⟩)) few
    have pos : B.Nonempty := by
      have lo := r.critical.min_degree wt
      by_contra! no
      rw [no] at degree
      simp [degIn,anchors] at degree
      unfold degIn anchors at lo lt
      omega
    have below : anchors K T w ⊆ anchors G T w :=
      fun _ h => mem_anchors.mpr ⟨(mem_anchors.mp h).1,r.host (mem_anchors.mp h).2⟩
    have le : degIn K T w ≤ 5 := (card_le_card below).trans (cap wt)
    have split : T.erase w = S ∪ B := by rw [all,erase_union_distrib,erase_eq_of_notMem off,
      erase_insert (show w ∉ B from notMem_erase w (T \ S))]
    have sep : Disjoint S B := dis.mono_right (subset_insert ..)
    have lower := r.critical.erase_cut wt le split sep r.meets pos
    rw [crossing_comm] at cost
    have cut : crossing K S B = 2 := by omega
    have high := (TwoExits.rigid r.critical split wt sep r.meets pos cut le).1
    have same := eq_of_subset_of_card_le below (show degIn G T w ≤ degIn K T w by
      rw [high]; exact cap wt)
    refine ⟨wt,high,?_⟩
    have pay' (v) (hv : v ∈ S) :
        degIn K B v ≤ if v ∈ L ∧ ¬ G.Adj x v ∧ ¬ G.Adj w v then 1 else 0 := by
      by_cases nz : 0 < degIn K B v
      · obtain ⟨z,hz⟩ := card_pos.mp nz
        obtain ⟨zb,vz⟩ := mem_anchors.mp hz
        have nw : ¬ G.Adj w v := fun e =>
          (TwoExits.avoids r.critical split wt sep r.meets pos cut le hv zb vz).1
            (mem_anchors.mp (same.ge (mem_anchors.mpr ⟨sub hv,e⟩))).2
        have nx : ¬ G.Adj x v := fun e => nw (reverse v hv e)
        simpa [nw,nx] using pay v hv
      omega
    have total := sum_le_sum pay'
    rw [← card_filter,← crossing,crossing_comm,cut] at total
    have eq : (S.filter fun v => v ∈ L ∧ ¬ G.Adj x v ∧ ¬ G.Adj w v) =
        ((S ∩ L).filter fun v => ¬ G.Adj x v ∧ ¬ G.Adj w v) := by ext; simp [and_assoc]
    rwa [eq] at total
  have eq : B = T \ S := erase_eq_of_notMem (fun m => wt (mem_sdiff.mp m).1)
  rw [eq] at cost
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
#print axioms Return.two_cuts
#print axioms Return.budget
#print axioms Return.tiny
end ThreeEdges
