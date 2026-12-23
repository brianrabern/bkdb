import DirectParent

/-! # XIV §2. What a pair of deleted rows can cover. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R A B K : Finset V} {s v a b : V}

omit [Fintype V] in
theorem pair_cover (sub : K ⊆ nb G R {s,v}) :
    K ⊆ R ∧ K ⊆ anchors G K s ∪ anchors G K v := by
  have hit (u) (i : u ∈ K) : u ∈ R ∧ (G.Adj s u ∨ G.Adj v u) := by
    obtain ⟨j,w,k,e⟩ := mem_nb.mp (sub i)
    simp only [mem_insert,mem_singleton] at k
    rcases k with rfl | rfl
    · exact ⟨j,.inl e⟩
    exact ⟨j,.inr e⟩
  exact ⟨fun _ i => (hit _ i).1,fun _ i => mem_union.mpr ((hit _ i).2.imp
    (fun e => mem_anchors.mpr ⟨i,e⟩) (fun e => mem_anchors.mpr ⟨i,e⟩))⟩

theorem diamond_bound (m : Minimum G) (d : Tips.Display G A a b)
    (o : s ∉ A ∪ {a,b}) (miss : ∃ x ∈ A, ¬ G.Adj s x) : degIn G (A ∪ {a,b}) s ≤ 2 := by
  obtain ⟨x,hx,e⟩ := miss
  by_cases h : ∃ u ∈ A, G.Adj s u
  · obtain ⟨u,i,k⟩ := h
    exact d.partial_contacts m.childMinimal (mem_sdiff.mpr ⟨mem_univ _,o⟩) i hx k.symm
      (fun e' => e e'.symm)
  exact (card_le_card (t := {a,b}) (s := anchors G (A ∪ {a,b}) s)
    (fun _ i => (mem_union.mp (mem_anchors.mp i).1).resolve_left
      (fun j => h ⟨_,j,(mem_anchors.mp i).2⟩))).trans card_le_two

theorem no_diamond (m : Minimum G) (d : Tips.Display G A a b)
    (n : A.card = 5) (sub : A ∪ {a,b} ⊆ nb G R {s,v})
    (so : s ∉ R) (vo : v ∉ R) (cs : degIn G R s ≤ 4) (cv : degIn G R v ≤ 5)
    (special : degIn G R v ≤ 4 ∨ ¬ G.Adj s a) : False := by
  obtain ⟨le,hit⟩ := pair_cover sub
  have lower := (card_le_card hit).trans (card_union_le ..)
  rw [card_union_of_disjoint d.disjoint,n,card_pair d.ne] at lower
  have inc := subset_union_left.trans le
  have small : ∃ x ∈ A, ¬ G.Adj s x := by
    by_contra! full
    exact (show ¬ 5 ≤ 4 by decide) (n ▸ (le_degIn_of_subset inc full).trans cs)
  have one := diamond_bound m d (fun h => so (le h)) small
  by_cases h : ∃ x ∈ A, ¬ G.Adj v x
  · have two := diamond_bound m d (fun h => vo (le h)) h
    unfold degIn at one two
    omega
  push Not at h
  have big := le_degIn_of_subset inc h
  have sa := special.resolve_left (by omega)
  have va : G.Adj v a := (mem_anchors.mp ((mem_union.mp
    (hit (mem_union_right _ (mem_insert_self ..)))).resolve_left
      (fun k => sa (mem_anchors.mp k).2))).2
  have k := le_degIn_of_subset (G := G) (v := v)
    (insert_subset (le (mem_union_right _ (mem_insert_self ..))) inc)
    (by intro x i; rcases mem_insert.mp i with rfl | j; exact va; exact h _ j)
  rw [card_insert_of_notMem d.out.1,n] at k
  omega

theorem six_unique (m : Minimum G) (so : s ∉ R) (vo : v ∉ R)
    (cs : degIn G R s ≤ 4) (cv : degIn G R v ≤ 4)
    (ha : G.IsNClique 6 A) (hb : G.IsNClique 6 B)
    (sa : A ⊆ nb G R {s,v}) (sb : B ⊆ nb G R {s,v}) : A = B := by
  have sub := union_subset sa sb
  have no : ¬ HasSeven G (A ∪ B) := by
    rintro ⟨Q,l,cl⟩
    exact BK9.F.Parts.noCover m cs cv (l.trans sub) cl.card_eq.ge
      (fun _ i _ j => cl.isClique i j)
  have upper := (card_le_card sub).trans nb_pair_le
  have sum := card_union_add_card_inter A B
  rw [ha.card_eq,hb.card_eq] at sum
  by_cases full : (A ∩ B).card = 6
  · exact (eq_of_subset_of_card_le inter_subset_left (by rw [full,ha.card_eq])).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by rw [full,hb.card_eq]))
  have cap := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
  rw [ha.card_eq] at cap
  have four : (A ∩ B).card ≠ 4 := fun e => no (seven_of_four m ha hb e)
  have n : (A ∩ B).card = 5 := by omega
  obtain ⟨a,h⟩ := card_eq_one.mp (show (A \ B).card = 1 by
    have := card_sdiff_add_card_inter A B; rw [ha.card_eq,n] at this; omega)
  obtain ⟨b,k⟩ := card_eq_one.mp (show (B \ A).card = 1 by
    have := card_sdiff_add_card_inter B A; rw [hb.card_eq,inter_comm,n] at this; omega)
  obtain ⟨ai,ao⟩ := mem_sdiff.mp (show a ∈ A \ B by rw [h]; simp)
  obtain ⟨bi,bo⟩ := mem_sdiff.mp (show b ∈ B \ A by rw [k]; simp)
  have ab : ¬ G.Adj a b := by
    intro e
    refine no ⟨insert a B,insert_subset (mem_union_left _ ai) subset_union_right,hb.insert ?_⟩
    intro x i
    by_cases j : x ∈ A
    · exact ha.isClique ai j (fun f => ao (f.symm ▸ i))
    have eq := mem_singleton.mp (show x ∈ ({b} : Finset V) by rw [← k]; exact mem_sdiff.mpr ⟨i,j⟩)
    exact eq.symm ▸ e
  have d : Tips.Display G (A ∩ B) a b :=
    ⟨fun _ i _ j => ha.isClique (mem_inter.mp i).1 (mem_inter.mp j).1,by omega,
      fun e => ao (e.symm ▸ bi),ab,
      fun _ i => ha.isClique ai (mem_inter.mp i).1 (fun e => ao (e.symm ▸ (mem_inter.mp i).2)),
      fun _ i => hb.isClique bi (mem_inter.mp i).2 (fun e => bo (e.symm ▸ (mem_inter.mp i).1))⟩
  exact (no_diamond m d n (union_subset (inter_subset_left.trans sa)
    (insert_subset (sa ai) (singleton_subset_iff.mpr (sb bi)))) so vo cs
    (cv.trans (by decide)) (.inl cv)).elim

end BK9.V3.Direct
