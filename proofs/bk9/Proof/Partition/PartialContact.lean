import Partition.TiedSwap

/-! # A353 v2 VI §4. Contacts with incomplete fours on the receiving side -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {B H C U Q : Finset V} {x y z v : V}

/-- At y, the only four on B is incomplete to the proposed transfer x. -/
structure PartialContact (G : SimpleGraph V) (B : Finset V) (x y : V) : Prop where
  mem : y ∈ B
  adj : G.Adj x y
  node : ∃ U ⊆ B, G.IsNClique 4 U ∧ y ∈ U
  incomplete : ∀ U ⊆ B, G.IsNClique 4 U → y ∈ U → ¬ Completes G U x

theorem partial_counted (comp : C ∈ counted G B) (sub : U ⊆ C)
    (four : G.IsNClique 4 U) (yu : y ∈ U) (edge : G.Adj x y) (miss : ¬ Completes G U x) :
    PartialContact G B x y := by
  obtain ⟨inc,tree,closed⟩ := mem_counted.mp comp
  refine ⟨inc (sub yu),edge,⟨U,sub.trans inc,four,yu⟩,?_⟩
  intro Q qb q yq
  have eq := tree.fours q four (clique_closed closed qb q.isClique yq (sub yu)) sub yq yu
  exact eq.symm ▸ miss

variable [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem PartialContact.bridge (a : PartialContact G B x y) (fresh : x ∉ B)
    (new : C ∈ born G B x) :
    ∃ T ∈ lost G B x, y ∈ T ∧ ∀ z ∈ T, G.Adj x z → z = y := by
  have xc := born_mem new
  obtain ⟨sub,tree,closed⟩ := mem_counted.mp (mem_sdiff.mp new).1
  obtain ⟨Q,qc,four,xq,branch⟩ := tree.root xc
  have yc := closed x xc y (mem_insert_of_mem a.mem) a.adj
  have out : y ∉ Q := by
    intro yq
    obtain ⟨U,ub,u,yu⟩ := a.node
    have uc := clique_closed closed (ub.trans (subset_insert x B)) u.isClique yu yc
    have eq := tree.fours four u qc uc yq yu
    exact fresh (ub (eq ▸ xq))
  exact (branch y yc out a.adj).lost fresh closed sub a.adj

theorem PartialContact.free (a : PartialContact G B x y) (b : PartialContact G B x z)
    (diff : y ≠ z) (free : Free G B) (cap : degIn G B x ≤ 5) :
    Free G (insert x B) := by
  by_contra no
  obtain ⟨Q,sub,four⟩ := four_of_activation free no
  have inc : Q ⊆ B := sub.trans (filter_subset _ _)
  have hit : Completes G Q x := fun _ hv => (mem_anchors.mp (sub hv)).2
  have ya : y ∉ Q := fun h => a.incomplete _ inc four h hit
  have za : z ∉ Q := fun h => b.incomplete _ inc four h hit
  have le := (card_le_card (insert_subset (mem_anchors.mpr ⟨a.mem,a.adj⟩)
    (insert_subset (mem_anchors.mpr ⟨b.mem,b.adj⟩) sub))).trans cap
  rw [card_insert_of_notMem (by simp [ya,diff]),card_insert_of_notMem za,four.card_eq] at le
  omega

omit [DecidableRel G.Adj] in
theorem PartialContact.loss (a : PartialContact G B x y) (b : PartialContact G B x z)
    (diff : y ≠ z) (fresh : x ∉ B) (count : ∃ U ∈ counted G B, y ∈ U) :
    (counted G (insert x B)).card < (counted G B).card := by
  have eq := balance G B x
  rcases (born G B x).eq_empty_or_nonempty with empty | ⟨C,new⟩
  · obtain ⟨U,comp,yu⟩ := count
    have pos := card_pos.mpr (show (lost G B x).Nonempty from
      ⟨U,lost_of_touch fresh comp ⟨y,yu,a.adj⟩⟩)
    rw [empty,card_empty] at eq
    omega
  obtain ⟨S,hs,ys,only⟩ := a.bridge fresh new
  obtain ⟨T,ht,zt,_⟩ := b.bridge fresh new
  have ne : S ≠ T := fun e => diff (only z (e.symm ▸ zt) b.adj).symm
  have two := one_lt_card.mpr ⟨S,hs,T,ht,ne⟩
  have lim : (born G B x).card ≤ 1 := born_le_one
  omega

variable [Fintype V]

theorem Primary.partial (h : Primary G H B) (m : Reverse.Minimum G)
    (own : v ∈ H) (save : cost G H = cost G (H.erase v) + 5)
    (hit : y ∈ anchors G B v) (edge : G.Adj x y) (miss : ¬ Completes G (anchors G B v) x) :
    PartialContact G B x y := by
  have four := (h.opposite (m.degree_le _) own save).2.1
  refine ⟨(mem_anchors.mp hit).1,edge,⟨_,filter_subset _ _,four,hit⟩,?_⟩
  intro U sub u yu
  rw [h.opp_coincide m.degree_le own save sub u yu (mem_anchors.mp hit).2]
  exact miss

end BK9.V3.Partition
