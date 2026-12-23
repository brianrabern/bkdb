import Partition.TipReturn

/-! # A353 v2 V §3. Choosing the returning row of an exact two-tip display -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {P H : Finset V} {a b x p u : V}

/-- P + x is a core with exactly two independent tips. -/
structure TwoTips (G : SimpleGraph V) (P : Finset V) (x a b : V) : Prop where
  four : G.IsNClique 4 P
  xp : Completes G P x
  display : Tips.Display G (insert x P) a b
  only : ∀ u, Completes G (insert x P) u → u = a ∨ u = b

namespace TwoTips

omit [Fintype V] [DecidableRel G.Adj] in
theorem left (d : TwoTips G P x a b) : Completes G P a :=
  fun _ hv => d.display.left _ (mem_insert_of_mem hv)

omit [Fintype V] [DecidableRel G.Adj] in
theorem right (d : TwoTips G P x a b) : Completes G P b :=
  fun _ hv => d.display.right _ (mem_insert_of_mem hv)

omit [Fintype V] [DecidableRel G.Adj] in
theorem ax (d : TwoTips G P x a b) : G.Adj a x := d.display.left _ (mem_insert_self _ _)

omit [Fintype V] [DecidableRel G.Adj] in
theorem bx (d : TwoTips G P x a b) : G.Adj b x := d.display.right _ (mem_insert_self _ _)

theorem bound (d : TwoTips G P x a b) (m : Reverse.Minimum G)
    (mem : p ∈ insert x P) : degIn G (Tips.exterior (insert x P) a b) p ≤ 3 := by
  have hi := d.display.core_degree mem
  rw [(d.four.insert d.xp).card_eq] at hi
  have := m.degree_le p
  omega

theorem partial_bound (d : TwoTips G P x a b) (m : Reverse.Minimum G)
    (outer : u ∈ Tips.exterior (insert x P) a b) (mem : p ∈ insert x P) (hit : G.Adj p u) :
    degIn G (insert x P ∪ {a,b}) u ≤ 2 := by
  have bad : ¬ Completes G (insert x P) u := by
    intro cu
    apply (mem_sdiff.mp outer).2
    exact mem_union_right _ (by simpa using d.only u cu)
  unfold Completes at bad
  push Not at bad
  obtain ⟨v,hv,no⟩ := bad
  exact d.display.partial_contacts m.childMinimal outer mem hv hit (fun e => no e.symm)

/-- A stronger choice than avoiding a common exterior triple. Each
exterior neighbour of x can see at most one further row of P. -/
theorem choose (d : TwoTips G P x a b) (m : Reverse.Minimum G) :
    ∃ p ∈ P, ∀ u ∈ Tips.exterior (insert x P) a b, G.Adj x u → ¬ G.Adj p u := by
  by_contra! bad
  classical
  choose! f out adj hit using bad
  have cap : P.card ≤ degIn G (Tips.exterior (insert x P) a b) x := by
    apply card_le_card_of_injOn f (fun v hv => mem_anchors.mpr ⟨out _ hv,adj _ hv⟩)
    intro v hv t ht eq
    by_contra ne
    have e := hit t ht
    rw [← eq] at e
    have bound := d.partial_bound m (out v hv) (mem_insert_self _ _) (adj v hv)
    have inc : ({x,v,t} : Finset V) ⊆ anchors G (insert x P ∪ {a,b}) (f v) := by
      refine insert_subset (mem_anchors.mpr ⟨by simp,(adj _ hv).symm⟩) ?_
      refine insert_subset (mem_anchors.mpr ⟨mem_union_left _ (mem_insert_of_mem hv),(hit _ hv).symm⟩) ?_
      exact singleton_subset_iff.mpr (mem_anchors.mpr ⟨mem_union_left _ (mem_insert_of_mem ht),e.symm⟩)
    have le := card_le_card inc
    rw [card_insert_of_notMem (by simp [(d.xp _ hv).ne,(d.xp _ ht).ne]),card_pair ne] at le
    unfold degIn at bound
    omega
  have := d.bound m (mem_insert_self _ _)
  rw [d.four.card_eq] at cap
  omega

omit [DecidableRel G.Adj] in
theorem outside (far : Disjoint H P)
    (hu : u ∈ H \ {a,b}) (ne : u ≠ x) :
    u ∈ univ \ (insert x P ∪ {a,b}) := by
  obtain ⟨uh,miss⟩ := mem_sdiff.mp hu
  exact mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_left.mp far uh
    ((mem_insert.mp ((mem_union.mp h).resolve_right miss)).resolve_left ne)⟩

theorem returning (d : TwoTips G P x a b) (m : Reverse.Minimum G)
    (far : Disjoint H P) (free : Free G H) (mem : p ∈ P)
    (safe : ∀ u ∈ Tips.exterior (insert x P) a b, G.Adj x u → ¬ G.Adj p u) :
    degIn G (H \ {a,b}) p ≤ 4 ∧ Free G (insert p (H \ {a,b})) := by
  let E := anchors G (Tips.exterior (insert x P) a b) p
  have le : E.card ≤ 3 := d.bound m (mem_insert_of_mem mem)
  have split : anchors G (H \ {a,b}) p ⊆ insert x E := by
    intro u hu
    obtain ⟨uh,e⟩ := mem_anchors.mp hu
    by_cases eq : u = x
    · exact mem_insert.mpr (Or.inl eq)
    exact mem_insert_of_mem (mem_anchors.mpr ⟨outside far uh eq,e⟩)
  refine ⟨(card_le_card split).trans ((card_insert_le _ _).trans (by omega)),?_⟩
  by_contra no
  obtain ⟨Q,sub,q⟩ := four_of_activation (free.mono sdiff_subset) no
  have diff := exists_mem_notMem_of_card_lt_card (show E.card < Q.card by rw [q.card_eq]; omega)
  obtain ⟨v,vq,ve⟩ := diff
  have xq : x ∈ Q := ((mem_insert.mp (split (sub vq))).resolve_right ve) ▸ vq
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (Q.erase x).card by
    rw [card_erase_of_mem xq,q.card_eq]; decide)
  obtain ⟨ne,uq⟩ := mem_erase.mp hu
  obtain ⟨uh,e⟩ := mem_anchors.mp (sub uq)
  exact safe u (outside far uh ne) (q.isClique xq uq ne.symm) e

theorem inside (d : TwoTips G P x a b) (m : Reverse.Minimum G)
    {Q : Finset V} (four : Q.card = 4) (sub : Q ⊆ insert x P ∪ {a,b})
    (hit : Completes G Q u) : u ∈ insert x P ∪ {a,b} := by
  by_contra miss
  obtain ⟨v,vq,vt⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < Q.card by rw [card_pair d.display.ne,four]; decide)
  have hi := d.partial_bound m (mem_sdiff.mpr ⟨mem_univ _,miss⟩)
    ((mem_union.mp (sub vq)).resolve_right vt) (hit _ vq).symm
  have lo : Q.card ≤ degIn G (insert x P ∪ {a,b}) u :=
    card_le_card fun _ hv => mem_anchors.mpr ⟨sub hv,hit _ hv⟩
  omega

theorem old_support (d : TwoTips G P x a b) (m : Reverse.Minimum G) :
    support G P = (↑(insert x P ∪ {a,b}) : Set V) := by
  have sub : P ⊆ insert x P ∪ {a,b} := (subset_insert _ _).trans subset_union_left
  ext u
  change (u ∈ P ∨ Completes G P u) ↔ u ∈ insert x P ∪ {a,b}
  refine ⟨fun h => h.elim (fun hu => sub hu) (d.inside m d.four.card_eq sub),?_⟩
  intro hu
  rcases mem_union.mp hu with k | t
  · rcases mem_insert.mp k with rfl | up
    · exact Or.inr d.xp
    exact Or.inl up
  rcases mem_insert.mp t with rfl | eq
  · exact Or.inr d.left
  exact Or.inr ((mem_singleton.mp eq).symm ▸ d.right)

theorem new_support (d : TwoTips G P x a b) (m : Reverse.Minimum G) (hp : p ∈ P) :
    support G (insert a (P.erase p)) = (↑(insert a (insert x P)) : Set V) := by
  have six := (d.four.insert d.xp).insert d.display.left
  have sub : insert a (P.erase p) ⊆ insert a (insert x P) :=
    insert_subset_insert _ ((erase_subset _ _).trans (subset_insert _ _))
  have inc : insert a (P.erase p) ⊆ insert x P ∪ {a,b} := sub.trans (by
    apply insert_subset (by simp) subset_union_left)
  have four : (insert a (P.erase p)).card = 4 := by
    rw [card_insert_of_notMem (fun hv => d.left.outside (mem_erase.mp hv).2),
      card_erase_of_mem hp,d.four.card_eq]
  ext u
  change (u ∈ insert a (P.erase p) ∨ Completes G (insert a (P.erase p)) u) ↔ u ∈ insert a (insert x P)
  refine ⟨?_,fun hu => or_iff_not_imp_left.mpr fun out v hv =>
    six.isClique hu (sub hv) (fun e => out (e.symm ▸ hv))⟩
  rintro (uq | hit)
  · exact sub uq
  rcases mem_union.mp (d.inside m four inc hit) with k | t
  · exact mem_insert_of_mem k
  rcases mem_insert.mp t with rfl | eq
  · exact mem_insert_self _ _
  have no := (hit _ (mem_insert_self _ _)).symm
  rw [mem_singleton.mp eq] at no
  exact (d.display.nonedge no).elim

end TwoTips
end BK9.V3.Partition
