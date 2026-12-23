import StaticAddition
import CutExclusion
import OreContacts

/-! XII §2. Active groups and the disjoint type-U labels in the original witness. -/
namespace BK9.V3.Inactive
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S U Q X : Finset V} {P : Finset (Finset V)} {T : V → Finset V} {q v u : V}

abbrev four (T : V → Finset V) (q : V) := insert q (T q)
abbrev labels (U : Finset V) (T : V → Finset V) := U.biUnion (four T)
abbrev active (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V) := highs G S \ U
abbrev incoming (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U : Finset V) := degIn (exterior G P) (active G S U)

/-- The signed charge on a U four is distributed as one minus receipts at each vertex. -/
def cost (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U : Finset V) (T : V → Finset V) (v : V) :=
  if v ∈ active G S U then 4 - (group P v).card
  else (if v ∈ labels U T then 1 else 2) - incoming G S P U v

abbrev total (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U : Finset V) (T : V → Finset V) (X : Finset V) :=
  ∑ v ∈ X, cost G S P U T v

def Whole (U : Finset V) (T : V → Finset V) (X : Finset V) :=
  ∀ q ∈ U, ∀ v ∈ four T q, v ∈ X ↔ q ∈ X

/-- The original witness hypotheses used in the projection. P consists only of groups
with an active high. T indexes the three low mates at each inactive high in U. -/
structure Data (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U : Finset V) (T : V → Finset V) : Prop where
  critical : CriticalOn G S
  cap : ∀ v ∈ S, degIn G S v ≤ 5
  high : U ⊆ highs G S
  three : ∀ q ∈ U, (T q).card = 3
  low : ∀ q ∈ U, T q ⊆ lowPart G 4 S
  clique : ∀ q ∈ U, CliqueOn G (four T q)
  apart : ∀ q ∈ U, ∀ u ∈ U, q ≠ u → Disjoint (four T q) (four T u)
  support : ∀ Q ∈ P, Q ⊆ S
  size : ∀ Q ∈ P, Q.card ≤ 4
  disjoint : ∀ Q ∈ P, ∀ R ∈ P, Q ≠ R → Disjoint Q R
  contains : ∀ Q ∈ P, ∃ v ∈ Q, v ∈ active G S U
  cover : ∀ v ∈ active G S U, ∃ Q ∈ P, v ∈ Q
  star : ∀ Q ∈ P, ∀ v ∈ Q, v ∈ active G S U → ∀ u ∈ Q, v ≠ u → G.Adj v u
  separate : ∀ v ∈ active G S U, ∀ u ∈ active G S U, G.Adj v u → u ∈ group P v
  off : ∀ Q ∈ P, Disjoint Q U
  low_cap : ∀ v ∈ lowPart G 4 S, incoming G S P U v ≤ 2
  tip_cap : ∀ q ∈ U, degIn G (active G S U) q ≤ 1
  single : ∀ Q ∈ P, Q.card = 4 → ∀ v ∈ S \ Q, degIn G Q v ≤ 1
  eight_off : ∀ Q ∈ P, Q.card = 4 → Disjoint Q (labels U T)
  zero : ∀ Q ∈ P, Q.card = 4 → ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ¬G.Adj u v → incoming G S P U u = 0

namespace Data
variable (m : Data G S P U T)
include m

theorem sub : U ⊆ S := m.high.trans (filter_subset ..)
theorem four_sub (hq : q ∈ U) : four T q ⊆ S :=
  insert_subset (m.sub hq) ((m.low q hq).trans (filter_subset ..))
theorem tip_out (hq : q ∈ U) : q ∉ T q :=
  fun h => disjoint_left.mp StaticCore.high_low (m.high hq) (m.low _ hq h)
theorem size_four (hq : q ∈ U) : (four T q).card = 4 := by
  rw [four,card_insert_of_notMem (m.tip_out hq),m.three _ hq]
theorem sees (hq : q ∈ U) (hv : v ∈ T q) : G.Adj q v :=
  m.clique _ hq _ (mem_insert_self ..) _ (mem_insert_of_mem hv) (fun e => m.tip_out hq (e ▸ hv))
theorem triangle (hq : q ∈ U) : CliqueOn G (T q) :=
  fun _ a _ b => m.clique _ hq _ (mem_insert_of_mem a) _ (mem_insert_of_mem b)
theorem active_off (hv : v ∈ active G S U) : v ∉ labels U T := by
  intro h
  obtain ⟨q,hq,k⟩ := mem_biUnion.mp h
  rcases mem_insert.mp k with rfl | k
  · exact (mem_sdiff.mp hv).2 hq
  exact disjoint_left.mp StaticCore.high_low (mem_sdiff.mp hv).1 (m.low _ hq k)
theorem low_of (hs : v ∈ S) (nh : v ∉ highs G S) : v ∈ lowPart G 4 S := by
  have := m.critical.min_degree hs
  have := m.cap _ hs
  simp only [highs,lowPart,mem_filter,hs,true_and] at *
  omega
theorem group_eq (a : Q ∈ P) (b : v ∈ Q) : group P v = Q := by
  ext u
  rw [mem_group]
  constructor
  · rintro ⟨R,r,vr,ur⟩
    have eq : R = Q := by
      by_contra ne
      exact disjoint_left.mp (m.disjoint _ r _ a ne) vr b
    exact eq ▸ ur
  · exact fun h => ⟨Q,a,b,h⟩
theorem own (hv : v ∈ active G S U) : group P v ∈ P ∧ v ∈ group P v := by
  obtain ⟨Q,a,b⟩ := m.cover _ hv
  rw [m.group_eq a b]
  exact ⟨a,b⟩
theorem label_degree (hq : q ∈ U) (hv : v ∈ four T q) : degIn G (four T q) v = 3 := by
  have eq : anchors G (four T q) v = (four T q).erase v := by
    ext w
    rw [mem_anchors,mem_erase]
    exact ⟨fun k => ⟨k.2.ne.symm,k.1⟩,fun k => ⟨k.2,m.clique _ hq _ hv _ k.2 k.1.symm⟩⟩
  rw [degIn,eq,card_erase_of_mem hv,m.size_four hq]
theorem outside (hq : q ∈ U) (hv : v ∈ T q) : degIn G (S \ four T q) v = 1 := by
  have d := degIn_union (G := G) (disjoint_sdiff (s := four T q) (t := S)) v
  rw [union_sdiff_of_subset (m.four_sub hq),m.label_degree hq (mem_insert_of_mem hv),
    (mem_filter.mp (m.low _ hq hv)).2] at d
  omega

theorem label_cap (hl : v ∈ labels U T) : incoming G S P U v ≤ 1 := by
  obtain ⟨q,hq,vq⟩ := mem_biUnion.mp hl
  rcases mem_insert.mp vq with rfl | k
  · exact le_trans (card_le_card (show anchors (exterior G P) (active G S U) v ⊆
      anchors G (active G S U) v from fun _ h =>
        mem_anchors.mpr ⟨(mem_anchors.mp h).1,(mem_anchors.mp h).2.1⟩)) (m.tip_cap _ hq)
  apply le_trans _ (m.outside hq k).le
  apply card_le_card
  intro w hw
  obtain ⟨a,b⟩ := mem_anchors.mp hw
  exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp a).1).1,
    fun e => m.active_off a (mem_biUnion.mpr ⟨q,hq,e⟩)⟩,b.1⟩

theorem whole_card (w : Whole U T X) : (X ∩ labels U T).card = 4 * (X ∩ U).card := by
  have eq : X ∩ labels U T = (X ∩ U).biUnion (four T) := by
    ext v
    rw [mem_inter,labels,mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨a,q,hq,b⟩
      exact ⟨q,mem_inter.mpr ⟨(w q hq v b).mp a,hq⟩,b⟩
    rintro ⟨q,h,b⟩
    obtain ⟨a,hq⟩ := mem_inter.mp h
    exact ⟨(w q hq v b).mpr a,q,hq,b⟩
  have dis : Set.PairwiseDisjoint (↑(X ∩ U) : Set V) (four T) :=
    fun _ a _ b => m.apart _ (mem_inter.mp a).2 _ (mem_inter.mp b).2
  rw [eq,card_biUnion dis,sum_congr rfl (fun _ h => m.size_four (mem_inter.mp h).2),
    sum_const,smul_eq_mul,mul_comm]

end Data
end BK9.V3.Inactive
