import Reverse.Merge

/-! A-045, specialised to the absence of K₇. A single pair-merging
argument covers intersections of sizes two, three and four. -/
open Finset
namespace BK9.Reverse
open MuleLists MuleLemmas
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B R D U F : Finset V} {p q r s : V}

theorem extend_pairs (g : Minimum G) {c : V → ℕ} (hc : Good G c R)
    (hd : Disjoint D R) (hp : p ∈ R) (hr : r ∈ R) (hq : q ∈ R) (hs : s ∈ R)
    (pq : p ≠ q) (ps : p ≠ s) (rq : r ≠ q) (rs : r ≠ s) (qs : q ≠ s)
    (cp : c p = c q) (cr : c r = c s)
    (h : ∀ v ∈ D, G.Adj v q ∧ G.Adj v s ∧ G.Adj v p ∧ G.Adj v r) :
    ∃ f, (∀ v ∈ R, f v = c v) ∧ Good G f (R ∪ D) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨c,fun _ _ => rfl,by simpa using hc⟩
  | insert v D hv ih =>
    obtain ⟨f,e,d⟩ := ih (hd.mono_left (subset_insert ..)) fun x hx => h x (mem_insert_of_mem hx)
    have vr := disjoint_left.mp hd (mem_insert_self v D)
    have v0 : v ∉ R ∪ D := by simp [vr,hv]
    obtain ⟨vq,vs,_,_⟩ := h v (mem_insert_self ..)
    let N := anchors G (R ∪ D) v
    have sub : ({q,s} : Finset V) ⊆ N := insert_subset
      (mem_anchors.mpr ⟨mem_union_left _ hq,vq⟩)
      (singleton_subset_iff.mpr (mem_anchors.mpr ⟨mem_union_left _ hs,vs⟩))
    have small := card_sdiff_add_card_eq_card sub
    rw [card_pair qs] at small
    have deg : N.card ≤ 9 := (degIn_le_degree _ _).trans (g.degree_le v)
    have sz : (seen G f (R ∪ D) v).card ≤ 7 := by
      have t : seen G f (R ∪ D) v ⊆ (N \ {q,s}).image f := by
        intro a ha
        obtain ⟨x,hx,vx,rfl⟩ := mem_seen.mp ha
        by_cases xq : x = q
        · subst x
          exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨mem_anchors.mpr
            ⟨mem_union_left _ hp,(h v (mem_insert_self ..)).2.2.1⟩,by simp [pq,ps]⟩,
            by rw [e _ hp,e _ hq,cp]⟩
        by_cases xs : x = s
        · subst x
          exact mem_image.mpr ⟨r,mem_sdiff.mpr ⟨mem_anchors.mpr
            ⟨mem_union_left _ hr,(h v (mem_insert_self ..)).2.2.2⟩,by simp [rq,rs]⟩,
            by rw [e _ hr,e _ hs,cr]⟩
        exact mem_image_of_mem f (mem_sdiff.mpr ⟨mem_anchors.mpr ⟨hx,vx⟩,by simp [xq,xs]⟩)
      exact (card_le_card t).trans (card_image_le.trans (by omega))
    obtain ⟨a,ha,n⟩ := exists_notMem_of_card (L := range 8) (F := seen G f (R ∪ D) v)
      (by rw [card_range]; omega)
    refine ⟨Function.update f v a,fun u hu => ?_,?_⟩
    · rw [Function.update_of_ne (fun e : u = v => vr (e ▸ hu)),e u hu]
    · rw [union_insert]
      exact extend_one d v0 (mem_range.mp ha) n

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem no_large (f : G.CliqueFree 7) (K : Finset V) (l : 7 ≤ K.card)
    (c : CliqueOn G K) : False := by
  obtain ⟨S,s,h⟩ := exists_subset_card_eq l
  exact f S ⟨fun _ ha _ hb => c _ (s ha) _ (s hb),h⟩


theorem forbid (g : Minimum G) (f : G.CliqueFree 7) (fs : F ⊆ U) (fl : 2 ≤ F.card)
    (many : ∀ v ∈ U, 5 ≤ degIn G U v)
    (full : ∀ v ∈ F, ∀ u ∈ U \ F, G.Adj v u)
    (hp : p ∈ U \ F) (hq : q ∈ U \ F) (hr : r ∈ U \ F) (hs : s ∈ U \ F)
    (npq : ¬ G.Adj p q) (nrs : ¬ G.Adj r s) (pq : p ≠ q) (pr : p ≠ r)
    (ps : p ≠ s) (rq : r ≠ q) (qs : q ≠ s) (rs : r ≠ s) : False := by
  let P : Finset V := {p,q} ∪ ({r,s} : Finset V)
  let R := (univ \ U) ∪ P
  let D := (U \ F) \ P
  have pu : P ⊆ U \ F := union_subset (insert_subset hp (singleton_subset_iff.mpr hq))
    (insert_subset hr (singleton_subset_iff.mpr hs))
  have a : {p,q} ⊆ R := subset_union_left.trans subset_union_right
  have b : {r,s} ⊆ R := subset_union_right.trans subset_union_right
  have bound : ∀ x ∈ U \ F, degIn G (R \ P) x ≤ 4 := by
    intro x hx
    have hl := many x (mem_sdiff.mp hx).1
    have o := deg_compl g.childMinimal U x
    refine (degIn_mono ?_ x).trans (show degIn G (univ \ U) x ≤ 4 by omega)
    intro u hu
    exact (mem_union.mp (mem_sdiff.mp hu).1).resolve_right (mem_sdiff.mp hu).2
  obtain ⟨c,hc,cp,cr⟩ := merge_sharp g.childMinimal G (fun _ _ e => e)
    a b (by simp [pr.symm,ps.symm,rq,qs.symm]) (indep_pair npq) (indep_pair nrs)
    (Or.inr (by rw [card_pair pq])) (fun v _ _ _ => (degIn_le_degree _ _).trans (g.degree_le v))
    (Nat.add_le_add_right (nb_pair_le.trans (Nat.add_le_add (bound _ hp) (bound _ hq))) 1)
    (Nat.add_le_add_right (nb_pair_le.trans (Nat.add_le_add (bound _ hr) (bound _ hs))) 1)
    (fun K _ h => no_large f K (by omega)) (fun K _ h => no_large f K (by omega))
    (fun K _ h => no_large f K (by omega)) (fun K _ _ h => no_large f K (by omega))
  have eq : R ∪ D = univ \ F := by
    ext v
    simp only [R,D,mem_union,mem_sdiff,mem_univ,true_and]
    have : v ∈ P → v ∈ U ∧ v ∉ F := fun h => mem_sdiff.mp (pu h)
    have : v ∈ F → v ∈ U := fun h => fs h
    tauto
  have dj : Disjoint D R := by
    apply disjoint_left.mpr
    intro v hv h
    obtain ⟨e,m⟩ := mem_sdiff.mp hv
    exact (mem_sdiff.mp ((mem_union.mp h).resolve_right m)).2 (mem_sdiff.mp e).1
  obtain ⟨w,e,hw⟩ := extend_greedy hc dj (by
    intro v hv
    have l := le_degIn_of_subset (G := G) (v := v) (Subset.refl F)
      (fun u hu => (full u hu v (mem_sdiff.mp hv).1).symm)
    have := deg_compl g.childMinimal F v
    rw [eq]
    omega)
  have pp := a (mem_insert_self ..)
  have qq := a (mem_insert_of_mem (mem_singleton_self ..))
  have rr := b (mem_insert_self ..)
  have ss := b (mem_insert_of_mem (mem_singleton_self ..))
  obtain ⟨w',_,hw'⟩ := extend_pairs (D := F) g hw (by rw [eq]; exact disjoint_sdiff)
    (mem_union_left _ pp) (mem_union_left _ rr) (mem_union_left _ qq) (mem_union_left _ ss)
    pq ps rq rs qs (by rw [e _ pp,e _ qq]; exact cp _ (by simp) _ (by simp))
    (by rw [e _ rr,e _ ss]; exact cr _ (by simp) _ (by simp))
    (fun v hv => ⟨full _ hv _ hq,full _ hv _ hs,full _ hv _ hp,full _ hv _ hr⟩)
  rw [eq,sdiff_union_of_subset (subset_univ F)] at hw'
  exact no_good g.childMinimal hw'


omit [Fintype V] [DecidableRel G.Adj] in
theorem miss_cross (f : G.CliqueFree 7) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (x : V) (hx : x ∈ A \ B) : ∃ y ∈ B \ A, ¬ G.Adj x y := by
  by_contra! n
  obtain ⟨xa,xb⟩ := mem_sdiff.mp hx
  refine f (insert x B) (b.insert fun y hy => ?_)
  by_cases ya : y ∈ A
  · exact a.isClique xa ya (by rintro rfl; contradiction)
  exact n _ (mem_sdiff.mpr ⟨hy,ya⟩)

omit [Fintype V] [DecidableRel G.Adj] in
theorem cross_pairs (f : G.CliqueFree 7) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (l : 2 ≤ (A \ B).card) :
    ∃ p ∈ A \ B, ∃ r ∈ A \ B, ∃ q ∈ B \ A, ∃ s ∈ B \ A,
      p ≠ r ∧ q ≠ s ∧ ¬ G.Adj p q ∧ ¬ G.Adj r s := by
  obtain ⟨p,hp,r,hr,ne⟩ := one_lt_card.mp l
  obtain ⟨q,hq,n⟩ := miss_cross f a b p hp
  obtain ⟨s,hs,m⟩ := miss_cross f a b r hr
  by_cases dif : q ≠ s
  · exact ⟨p,hp,r,hr,q,hq,s,hs,ne,dif,n,m⟩
  have h := card_sdiff_add_card_inter B A
  rw [inter_comm] at h
  have := card_sdiff_add_card_inter A B
  have := a.card_eq
  have := b.card_eq
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((B \ A).erase q).card by
    rw [card_erase_of_mem hq]; omega)
  obtain ⟨wq,ww⟩ := mem_erase.mp hw
  obtain ⟨t,ht,d⟩ := miss_cross f b a w ww
  by_cases e : p = t
  · subst t
    exact ⟨p,hp,r,hr,w,ww,s,hs,ne,by grind,fun h => d h.symm,m⟩
  exact ⟨p,hp,t,ht,q,hq,w,ww,e,wq.symm,n,fun h => d h.symm⟩

theorem Minimum.overlap (g : Minimum G) (f : G.CliqueFree 7) : Overlap G := by
  intro A B a b h
  let F := A ∩ B
  let U := A ∪ B
  have full : ∀ v ∈ F, ∀ u ∈ U, u ≠ v → G.Adj v u := by
    intro v hv u hu ne
    obtain ⟨va,vb⟩ := mem_inter.mp hv
    exact (mem_union.mp hu).elim (fun ua => a.isClique va ua ne.symm)
      (fun ub => b.isClique vb ub ne.symm)
  have fs : F ⊆ U := inter_subset_left.trans subset_union_left
  obtain ⟨v,va,vb⟩ := not_disjoint_iff.mp h
  have hv : v ∈ F := mem_inter.mpr ⟨va,vb⟩
  have e := (le_degIn_of_subset (G := G) (v := v) (erase_subset v U)
    (fun u hu => full v hv u (mem_erase.mp hu).2 (mem_erase.mp hu).1)).trans
      ((degIn_le_degree _ _).trans (g.degree_le v))
  rw [card_erase_of_mem (fs hv)] at e
  have c : U.card + F.card = A.card + B.card := card_union_add_card_inter ..
  rw [a.card_eq,b.card_eq] at c
  change 5 ≤ F.card
  by_contra! l
  have split : (A \ B).card + F.card = 6 :=
    (card_sdiff_add_card_inter A B).trans a.card_eq
  obtain ⟨p,hp,r,hr,q,hq,s,hs,pr,qs,n,m⟩ := cross_pairs f a b (by omega)
  have u : A \ B ⊆ U \ F := by intro x; simp [U,F]; tauto
  have w : B \ A ⊆ U \ F := by intro x; simp [U,F]; tauto
  have ne : ∀ x ∈ A \ B, ∀ y ∈ B \ A, x ≠ y := by
    rintro x hx _ hy rfl
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  refine forbid g f fs (by omega) ?_ ?_ (u hp) (w hq) (u hr) (w hs) n m
    (ne _ hp _ hq) pr (ne _ hp _ hs) (ne _ hr _ hq) qs (ne _ hr _ hs)
  · intro x hx
    rcases mem_union.mp hx with ha|hb
    · exact le_trans (show 5 ≤ degIn G A x by have := clique_deg a ha; omega)
        (degIn_mono subset_union_left _)
    · exact le_trans (show 5 ≤ degIn G B x by have := clique_deg b hb; omega)
        (degIn_mono subset_union_right _)
  · intro x hx y hy
    exact full x hx y (mem_sdiff.mp hy).1 (by rintro rfl; exact (mem_sdiff.mp hy).2 hx)

end BK9.Reverse
