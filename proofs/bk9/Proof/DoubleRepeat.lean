import Piece

/-!
# A353 v2 III §1–2, two prescribed repeats

Adapted from the user's Base/OverlapF.lean. The four-contact cap there
does not apply to a five meeting a seven in two vertices. We allow five
contacts per end and require a total of at most eight per cross pair.
-/

open Finset
namespace BK9.V3.Tips
open Reverse MuleLists MuleLemmas K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X K U F : Finset V} {p q r s : V}

theorem at_most_three (g : Minimum G) (h : degIn G K p ≤ 5) (n : 7 ≤ K.card)
    (cl : CliqueOn G K) : degIn G K p ≤ 3 := by
  have off : p ∉ K := by
    intro m
    have := clique_deg (show G.IsNClique K.card K from ⟨fun _ x _ y => cl _ x _ y,rfl⟩) m
    omega
  have a : (anchors G K p).card ≤ 5 := h
  have u := card_sdiff_add_card_eq_card (show anchors G K p ⊆ K from filter_subset ..)
  obtain ⟨i,im,j,jm,ne⟩ := one_lt_card.mp (show 1 < (K \ anchors G K p).card by omega)
  obtain ⟨ik,x⟩ := mem_sdiff.mp im
  obtain ⟨jk,y⟩ := mem_sdiff.mp jm
  exact BK9.F.three g (show G.IsNClique K.card K from ⟨fun _ a _ b => cl _ a _ b,rfl⟩)
    off ik jk ne (fun e => x (mem_anchors.mpr ⟨ik,e⟩)) (fun e => y (mem_anchors.mpr ⟨jk,e⟩))

theorem no_seven_cover (g : Minimum G) (hp : degIn G X p ≤ 5) (hq : degIn G X q ≤ 5)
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
  have := at_most_three g ((degIn_mono sub p).trans hp) n cl
  have := at_most_three g ((degIn_mono sub q).trans hq) n cl
  omega

/-- Cost of one of the two cross pairs, measured off the entire display U. -/
def Fits (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (p q : V) : Prop :=
  degIn G (univ \ U) p ≤ 5 ∧ degIn G (univ \ U) q ≤ 5 ∧
    degIn G (univ \ U) p + degIn G (univ \ U) q ≤ 8

/-- If F consists of at least two universal vertices, two disjoint repeat
pairs with these costs save two colours and allow all of F to finish. -/
theorem double_repeat (g : Minimum G) (fs : F ⊆ U) (fl : 2 ≤ F.card)
    (full : ∀ v ∈ F, ∀ u ∈ U \ F, G.Adj v u)
    (hp : p ∈ U \ F) (hq : q ∈ U \ F) (hr : r ∈ U \ F) (hs : s ∈ U \ F)
    (npq : ¬ G.Adj p q) (nrs : ¬ G.Adj r s) (pq : p ≠ q) (pr : p ≠ r)
    (ps : p ≠ s) (rq : r ≠ q) (qs : q ≠ s) (rs : r ≠ s)
    (left : Fits G U p q) (right : Fits G U r s) : False := by
  let P : Finset V := {p,q} ∪ ({r,s} : Finset V)
  let R := (univ \ U) ∪ P
  let D := (U \ F) \ P
  have pu : P ⊆ U \ F := union_subset (insert_subset hp (singleton_subset_iff.mpr hq))
    (insert_subset hr (singleton_subset_iff.mpr hs))
  have a : {p,q} ⊆ R := subset_union_left.trans subset_union_right
  have b : {r,s} ⊆ R := subset_union_right.trans subset_union_right
  have old : R \ P ⊆ univ \ U := fun _ h =>
    (mem_union.mp (mem_sdiff.mp h).1).resolve_right (mem_sdiff.mp h).2
  have cost (x y) (e : Fits G U x y) : (nb G (R \ P) {x, y}).card + 1 ≤ 9 := by
    have t := (card_le_card (nb_mono (G := G) (S := {x, y}) old)).trans nb_pair_le
    exact Nat.add_le_add_right (t.trans e.2.2) 1
  have block (x y) (e : Fits G U x y) (K) (h : K ⊆ nb G (R \ P) {x, y})
      (n : 7 ≤ K.card) (c : CliqueOn G K) : False :=
    no_seven_cover g e.1 e.2.1 (h.trans (nb_mono old)) n c
  obtain ⟨c,hc,cp,cr⟩ := merge_sharp g.childMinimal G (fun _ _ e => e)
    a b (by simp [pr.symm,ps.symm,rq,qs.symm]) (indep_pair npq) (indep_pair nrs)
    (Or.inr (by rw [card_pair pq])) (fun v _ _ _ => (degIn_le_degree _ _).trans (g.degree_le v))
    (cost _ _ left) (cost _ _ right) (fun K _ n cl => no_K9 g.childMinimal n cl)
    (fun K h n => block _ _ left K h (by omega))
    (fun K h n => block _ _ right K h (by omega))
    (fun K h _ n => block _ _ left K h (by omega))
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



end BK9.V3.Tips
