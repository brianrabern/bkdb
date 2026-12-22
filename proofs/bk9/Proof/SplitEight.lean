import SplitHighs
import DiamondLists
import OreContacts

/-! # Excluding a high on a four-row group coming from an eight -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S Q : Finset V} {a b u v : V}

theorem LowSplitOn.no_omission (l : LowSplitOn G S) (h : CriticalOn G S)
    (cap : ∀ z ∈ S, degIn G S z ≤ 5)
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (lu : degIn G S u = 4) (lv : degIn G S v = 4)
    (ab : G.Adj a b) (au : G.Adj a u) (bu : G.Adj b u) (av : G.Adj a v) (bv : G.Adj b v)
    (ne : u ≠ v) (missing : ¬ G.Adj u v) : False := by
  have highA : HighAt G S a := by
    have low : degIn G S a ≠ 4 := fun eq => missing
      (h.no_diamond ha hb hu hv eq (cap _ hb) lu lv ab au bu av bv ne)
    have := cap _ ha
    have := h.min_degree ha
    exact ⟨ha,by omega⟩
  have highB : HighAt G S b := by
    have low : degIn G S b ≠ 4 := fun eq => missing
      (h.no_diamond hb ha hu hv eq (cap _ ha) lu lv ab.symm bu au bv av ne)
    have := cap _ hb
    have := h.min_degree hb
    exact ⟨hb,by omega⟩
  exact l.no_double_contact highA highB ab hu hv ne au bu av bv

theorem FiveOreOn.no_intact_eight (ore : FiveOreOn G S) (cap : ∀ z ∈ S, degIn G S z ≤ 5)
    (sub : Q ⊆ S) (size : Q.card = 4) (cl : CliqueOn G Q)
    (high : ∃ a ∈ Q, HighAt G S a)
    (single : ∀ v ∈ S \ Q, degIn G Q v ≤ 1) : False := by
  obtain ⟨a,_,ha,da⟩ := high
  have large : S.card ≠ 5 := by
    have := degIn_card (G := G) ha
    omega
  rcases ore.zero_contacts sub cl size (zero_budget_iff.mpr cap) large with
      ⟨v,hv,out,_,hit⟩ | ⟨v,_,_,⟨hv,out,_,hit⟩,_⟩
  · have := single _ (mem_sdiff.mpr ⟨hv,out⟩)
    omega
  · have := single _ (mem_sdiff.mpr ⟨hv,out⟩)
    omega

theorem LowSplitOn.no_eight (l : LowSplitOn G S) (h : CriticalOn G S)
    (cap : ∀ z ∈ S, degIn G S z ≤ 5) (sub : Q ⊆ S) (size : Q.card = 4)
    (high : ∃ a ∈ Q, HighAt G S a)
    (single : ∀ v ∈ S \ Q, degIn G Q v ≤ 1)
    (omitted : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ¬ G.Adj u v → degIn G S u = 4 ∧
      ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ¬ G.Adj a b → s(a,b) = s(u,v)) : False := by
  by_cases cl : CliqueOn G Q
  · exact l.ore.no_intact_eight cap sub size cl high single
  unfold CliqueOn at cl
  push Not at cl
  obtain ⟨u,hu,v,hv,ne,miss⟩ := cl
  obtain ⟨lu,only⟩ := omitted u hu v hv ne miss
  have lv := (omitted v hv u hu ne.symm (fun e => miss e.symm)).1
  let R := (Q.erase u).erase v
  have card : R.card = 2 := by
    unfold R
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hv⟩),card_erase_of_mem hu,size]
  have info {w} (hw : w ∈ R) : w ∈ Q ∧ ∀ z ∈ Q, w ≠ z → G.Adj w z := by
    obtain ⟨wv,h'⟩ := mem_erase.mp hw
    obtain ⟨wu,hq⟩ := mem_erase.mp h'
    refine ⟨hq,?_⟩
    intro z hz diff
    by_contra no
    rcases Sym2.eq_iff.mp (only _ hq _ hz diff no) with eq | eq
    · exact wu eq.1
    · exact wv eq.1
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (by rw [card]; decide : 1 < R.card)
  obtain ⟨aq,adjA⟩ := info ha
  obtain ⟨bq,adjB⟩ := info hb
  exact l.no_omission h cap (sub aq) (sub bq) (sub hu) (sub hv) lu lv (adjA _ bq ab)
    (adjA _ hu (mem_erase.mp (mem_erase.mp ha).2).1)
    (adjB _ hu (mem_erase.mp (mem_erase.mp hb).2).1)
    (adjA _ hv (mem_erase.mp ha).1) (adjB _ hv (mem_erase.mp hb).1) ne miss

end BK9.V3
