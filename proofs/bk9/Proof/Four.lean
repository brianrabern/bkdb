import OverlapF
open Finset
namespace BK9.F.Parts
open Hyper Reverse MuleLists MuleLemmas K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B R X K D U F : Finset V} {p q r s : V}

theorem small (g : Minimum G) (s : F ⊆ U) (n : 3 ≤ F.card)
    (all : ∀ v ∈ F, ∀ u ∈ U, u ≠ v → G.Adj v u) : U.card ≤ 8 := by
  obtain ⟨a,b,c,x,y,z,ab,ac,bc⟩ := two_lt_card_iff.mp n
  let S : Finset V := {a,b,c}
  have sub : S ⊆ U := insert_subset (s x) (pair_subset_of_mem (s y) (s z))
  have t := g.childMinimal.noSix a b c (all a x b (s y) ab.symm) (all a x c (s z) ac.symm)
    (all b y c (s z) bc.symm) (U \ S) (by
      intro i m
      obtain ⟨im,k⟩ := mem_sdiff.mp m
      simp only [S,mem_insert,mem_singleton,not_or] at k
      exact ⟨(all _ x _ im k.1).symm,(all _ y _ im k.2.1).symm,(all _ z _ im k.2.2).symm⟩)
  have := card_sdiff_add_card_eq_card sub
  have sz : S.card = 3 := by simp [S,ab,ac,bc]
  omega

theorem miss (g : Minimum G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (lo : 2 ≤ (A ∩ B).card) (hi : (A ∩ B).card < 4) (p) (h : p ∈ A \ B) :
    ∃ q ∈ B \ A, ¬ G.Adj p q := by
  by_contra! n
  obtain ⟨pa,pb⟩ := mem_sdiff.mp h
  have sub : insert p (A ∩ B) ⊆ A ∪ B := insert_subset (mem_union_left _ pa)
    (inter_subset_left.trans subset_union_left)
  have bd := small g sub (by rw [card_insert_of_notMem (by simp [pb])];omega) (by
    intro v hv u hu ne
    rcases mem_insert.mp hv with rfl|m
    · by_cases i : u ∈ A
      · exact a.isClique pa i ne.symm
      exact n _ (mem_sdiff.mpr ⟨(mem_union.mp hu).resolve_left i,i⟩)
    obtain ⟨i,j⟩ := mem_inter.mp m
    exact (mem_union.mp hu).elim (fun k => a.isClique i k ne.symm) (fun k => b.isClique j k ne.symm))
  have := card_union_add_card_inter A B
  rw [a.card_eq,b.card_eq] at this
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem cross_pairs (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (i : ∀ p ∈ A \ B, ∃ q ∈ B \ A, ¬ G.Adj p q) (j : ∀ q ∈ B \ A, ∃ p ∈ A \ B, ¬ G.Adj q p)
    (l : 2 ≤ (A \ B).card) :
    ∃ p ∈ A \ B, ∃ r ∈ A \ B, ∃ q ∈ B \ A, ∃ s ∈ B \ A,
      p ≠ r ∧ q ≠ s ∧ ¬ G.Adj p q ∧ ¬ G.Adj r s := by
  obtain ⟨p,hp,r,hr,ne⟩ := one_lt_card.mp l
  obtain ⟨q,hq,n⟩ := i p hp
  obtain ⟨s,hs,m⟩ := i r hr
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
  obtain ⟨t,ht,d⟩ := j w ww
  by_cases e : p = t
  · subst t
    exact ⟨p,hp,r,hr,w,ww,s,hs,ne,by grind,fun h => d h.symm,m⟩
  exact ⟨p,hp,t,ht,q,hq,w,ww,e,wq.symm,n,fun h => d h.symm⟩

theorem four (g : Minimum G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (h : Hit A B) : 4 ≤ (A ∩ B).card := by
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
  change 4 ≤ F.card
  by_contra! l
  have split : (A \ B).card + F.card = 6 :=
    (card_sdiff_add_card_inter A B).trans a.card_eq
  obtain ⟨p,hp,r,hr,q,hq,s,hs,pr,qs,n,m⟩ := cross_pairs a b
    (miss g a b (by change 2 ≤ F.card; omega) l)
    (miss g b a (by rw [inter_comm]; change 2 ≤ F.card; omega) (by rw [inter_comm]; exact l))
    (by omega)
  have u : A \ B ⊆ U \ F := by intro x; simp [U,F]; tauto
  have w : B \ A ⊆ U \ F := by intro x; simp [U,F]; tauto
  have ne : ∀ x ∈ A \ B, ∀ y ∈ B \ A, x ≠ y := by
    rintro x hx _ hy rfl
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  refine forbid g fs (by omega) ?_ ?_ (u hp) (w hq) (u hr) (w hs) n m
    (ne _ hp _ hq) pr (ne _ hp _ hs) (ne _ hr _ hq) qs (ne _ hr _ hs)
  · intro x hx
    rcases mem_union.mp hx with ha|hb
    · exact le_trans (show 5 ≤ degIn G A x by have := clique_deg a ha; omega)
        (degIn_mono subset_union_left _)
    · exact le_trans (show 5 ≤ degIn G B x by have := clique_deg b hb; omega)
        (degIn_mono subset_union_right _)
  · intro x hx y hy
    exact full x hx y (mem_sdiff.mp hy).1 (by rintro rfl; exact (mem_sdiff.mp hy).2 hx)


theorem connected (g : Minimum G) : Reverse.Parts G := by
  intro A B C a b c h i d
  have u : A ∩ B ∪ (B ∩ C) ⊆ B := union_subset inter_subset_right inter_subset_left
  have e := card_le_card u
  rw [card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_right d),b.card_eq] at e
  have := four g a b h
  have := four g b c i
  omega

end BK9.F.Parts
