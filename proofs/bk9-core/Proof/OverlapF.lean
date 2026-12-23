import Tight
import Reverse.Overlap
/- C001 via C002 and the verified Reverse.Overlap two-pair reduction. -/
open Finset
namespace BK9.F.Parts
open Reverse MuleLists MuleLemmas K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B R X K D U F : Finset V} {p q r s : V}

theorem limited (g : Minimum G) (h : degIn G K p ≤ 4) (n : 7 ≤ K.card)
    (cl : CliqueOn G K) : degIn G K p ≤ 3 := by
  have off : p ∉ K := by
    intro m
    have := clique_deg (show G.IsNClique K.card K from ⟨fun _ x _ y => cl _ x _ y,rfl⟩) m
    omega
  have a : (anchors G K p).card ≤ 4 := h
  have u := card_sdiff_add_card_eq_card (show anchors G K p ⊆ K from filter_subset ..)
  obtain ⟨i,im,j,jm,ne⟩ := one_lt_card.mp (show 1 < (K \ anchors G K p).card by omega)
  obtain ⟨ik,x⟩ := mem_sdiff.mp im
  obtain ⟨jk,y⟩ := mem_sdiff.mp jm
  exact three g (show G.IsNClique K.card K from ⟨fun _ a _ b => cl _ a _ b,rfl⟩)
    off ik jk ne (fun e => x (mem_anchors.mpr ⟨ik,e⟩)) (fun e => y (mem_anchors.mpr ⟨jk,e⟩))

theorem noCover (g : Minimum G) (hp : degIn G X p ≤ 4) (hq : degIn G X q ≤ 4)
    (s : K ⊆ nb G X {p,q}) (n : 7 ≤ K.card) (cl : CliqueOn G K) : False := by
  have sub : K ⊆ X := by
    intro i m
    obtain ⟨_,_,h⟩ := mem_biUnion.mp (s m)
    exact (mem_anchors.mp h).1
  have b : K ⊆ nb G K {p,q} := by
    intro i m
    obtain ⟨j,jm,h⟩ := mem_biUnion.mp (s m)
    exact mem_biUnion.mpr ⟨j,jm,mem_anchors.mpr ⟨m,(mem_anchors.mp h).2⟩⟩
  have l := (card_le_card b).trans nb_pair_le
  have := limited g ((degIn_mono sub p).trans hp) n cl
  have := limited g ((degIn_mono sub q).trans hq) n cl
  omega

theorem forbid (g : Minimum G) (fs : F ⊆ U) (fl : 2 ≤ F.card)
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
    (fun K _ n cl => g.cliqueFree K ⟨fun _ x _ y => cl _ x _ y,n⟩)
    (fun _ sub n => noCover g (bound _ hp) (bound _ hq) sub (by omega))
    (fun _ sub n => noCover g (bound _ hr) (bound _ hs) sub (by omega))
    (fun _ sub _ n => noCover g (bound _ hp) (bound _ hq) sub (by omega))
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


end BK9.F.Parts
