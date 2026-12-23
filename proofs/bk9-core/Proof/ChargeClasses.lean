import KernelBound

/-! # Which vertices send charge in the degree estimate for k = 5 -/

namespace BK9.V3.Charge
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {u v : V}

def InFour (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  ∃ Q ⊆ S, Q.card = 4 ∧ CliqueOn G Q ∧ v ∈ Q

/-- The part of degree class k outside all four-cliques. -/
noncomputable def pool (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (k : ℕ) := by
  classical
  exact S.filter (fun v => degIn G S v = k ∧ ¬ InFour G S v)

/-- A vertex of degree five sends charge precisely when it belongs to a four.
Every vertex of degree at least six also sends. -/
noncomputable def senders (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  (S.filter fun v => 5 ≤ degIn G S v) \ pool G S 5

omit [DecidableEq V] in
theorem mem_pool {k : ℕ} : v ∈ pool G S k ↔ v ∈ S ∧ degIn G S v = k ∧ ¬ InFour G S v :=
  by classical exact mem_filter

omit [DecidableEq V] in
theorem pool_sub (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (k : ℕ) :
    pool G S k ⊆ S := by classical exact filter_subset ..

theorem mem_senders :
    v ∈ senders G S ↔ (v ∈ S ∧ 5 ≤ degIn G S v) ∧ v ∉ pool G S 5 := by
  rw [senders, mem_sdiff, mem_filter]

theorem senders_sub (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    senders G S ⊆ S := sdiff_subset.trans (filter_subset ..)

variable (crit : CriticalOn G S)
    (unique : ∀ Q ⊆ S, Q.card = 4 → CliqueOn G Q → (Q.filter fun v => degIn G S v = 4).card ≤ 1)
    (covered : ∀ u ∈ S, ∀ v ∈ S, degIn G S u = 4 → degIn G S v = 4 → G.Adj u v →
      ∃ Q ⊆ S, Q.card = 4 ∧ CliqueOn G Q ∧ u ∈ Q)

include crit unique in
theorem received_four (four : InFour G S v) :
    2 ≤ degIn G (senders G S) v ∧ (degIn G S v = 4 → 3 ≤ degIn G (senders G S) v) := by
  obtain ⟨Q,sub,size,cl,hv⟩ := four
  let lows := Q.filter fun w => degIn G S w = 4
  have small : lows.card ≤ 1 := unique Q sub size cl
  have all : Q \ lows ⊆ senders G S := by
    intro w hw
    obtain ⟨hq,nl⟩ := mem_sdiff.mp hw
    have low : degIn G S w ≠ 4 := fun eq => nl (mem_filter.mpr ⟨hq,eq⟩)
    have := crit.min_degree (sub hq)
    exact mem_senders.mpr ⟨⟨sub hq,by omega⟩,fun mem =>
      (mem_pool.mp mem).2.2 ⟨Q,sub,size,cl,hq⟩⟩
  have inc := degIn_mono (G := G) all v
  have sum : degIn G lows v + degIn G (Q \ lows) v = 3 := by
    rw [← degIn_union disjoint_sdiff, union_sdiff_of_subset (show lows ⊆ Q from filter_subset ..)]
    have := cl.degIn_add_one hv
    omega
  have at_most : degIn G lows v ≤ 1 := (card_le_card (filter_subset ..)).trans small
  refine ⟨by omega, fun low => ?_⟩
  have inside : v ∈ lows := mem_filter.mpr ⟨hv,low⟩
  have none : degIn G lows v = 0 := by
    by_contra! ne
    obtain ⟨u,hu,e⟩ := degIn_pos_iff.mp (show 0 < degIn G lows v by omega)
    exact e.ne (card_le_one.mp small _ inside _ hu)
  omega

include covered in
omit [DecidableEq V] in
theorem pool_low_neighbor (hu : u ∈ pool G S 4) (hv : v ∈ S) (adj : G.Adj u v) :
    degIn G S v ≠ 4 := by
  obtain ⟨us,low,out⟩ := mem_pool.mp hu
  exact fun eq => out (covered u us v hv low eq adj)

include crit covered in
theorem received_pool (hu : u ∈ pool G S 4) :
    degIn G (senders G S) u + degIn G (pool G S 5) u = 4 := by
  have dis : Disjoint (senders G S) (pool G S 5) := sdiff_disjoint
  rw [← degIn_union dis]
  have all : anchors G (senders G S ∪ pool G S 5) u = anchors G S u := by
    ext v
    rw [mem_anchors, mem_anchors]
    refine ⟨fun h => ⟨union_subset (senders_sub ..) (pool_sub ..) h.1,h.2⟩, ?_⟩
    rintro ⟨hv,e⟩
    have := pool_low_neighbor covered hu hv e
    have := crit.min_degree hv
    by_cases mem : v ∈ pool G S 5
    · exact ⟨mem_union_right _ mem,e⟩
    · exact ⟨mem_union_left _ (mem_senders.mpr ⟨⟨hv,by omega⟩,mem⟩),e⟩
  exact (congrArg card all).trans (mem_pool.mp hu).2.1

include crit covered in
theorem pool_bound :
    crossing G (pool G S 4) (pool G S 5) ≤ (pool G S 4).card + 3 * (pool G S 5).card := by
  apply crit.crossing_bound (pool_sub ..) (pool_sub ..) (fun _ h => (mem_pool.mp h).2.1)
    (fun _ h => (mem_pool.mp h).2.1)
  intro a ha b hb e
  exact pool_low_neighbor covered ha (mem_pool.mp hb).1 e (mem_pool.mp hb).2.1

end BK9.V3.Charge
