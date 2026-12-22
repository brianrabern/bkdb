import Reverse.Trace

/-! Essential omissions and both extremal retained sets (A-089 §4). -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q P J D : Finset V} {X Y Z W : Finset (Finset V)} {r y : V}

structure Inner (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop extends Peak G D X where
  most : ∀ Y, Peak G D Y → Y.card ≤ X.card

theorem Inner.ge (h : Inner G D X) (g : Peak G D Y) : Y ⊆ X :=
  (subset_union_right (s₁ := X)).trans
    (eq_of_subset_of_card_le subset_union_left (h.most _ (h.toPeak.lattice g).2)).symm.subset

theorem inner_exists [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    ∃ X, Inner G D X := by
  classical
  obtain ⟨Y,m⟩ := marks_exists G D
  obtain ⟨X,hx,hm⟩ := exists_max_image (univ.filter (Peak G D)) card
    ⟨Y,mem_filter.mpr ⟨mem_univ _,m.toPeak⟩⟩
  exact ⟨X,(mem_filter.mp hx).2,fun T ht => hm _ (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

theorem Peak.eq (h : Peak G D X) (j : Peak G D Y) : score G D X = score G D Y :=
  (j.best _ h.nodes).antisymm (h.best _ j.nodes)

theorem keep_anti (J : Finset V) (s : X ⊆ Y) : keep J Y ⊆ keep J X := by
  intro z hz
  obtain ⟨a,b⟩ := mem_sdiff.mp hz
  exact mem_sdiff.mpr ⟨a,fun h => b (mem_cut.mpr (by
    obtain ⟨P,hp,hz⟩ := mem_cut.mp h
    exact ⟨P,s hp,hz⟩))⟩

def essential (G : SimpleGraph V) [DecidableRel G.Adj] (J Q : Finset V)
    (X : Finset (Finset V)) := Q.filter (fun r => 0 < degIn G (keep (J \ Q) X) r)

@[simp] theorem mem_essential :
    r ∈ essential G J Q X ↔ r ∈ Q ∧ 0 < degIn G (keep (J \ Q) X) r := mem_filter

namespace Whole

theorem essential_link (a : Whole G J Q) (hr : r ∈ essential G J Q X) :
    degIn G (keep (J \ Q) X) r = 1 := by
  obtain ⟨h,t⟩ := mem_essential.mp hr
  exact Nat.le_antisymm ((degIn_mono sdiff_subset r).trans (a.cap h)) t

theorem essential_count (a : Whole G J Q) (o : Peak G (J \ Q) Z) (n : Nodes G (J \ Q) X) :
    score G J X ≤ score G (J \ Q) Z + 30 + 2 * (essential G J Q X).card := by
  rw [a.fullScore n]
  have eq : links G Q (keep (J \ Q) X) = (essential G J Q X).card := by
    unfold links essential
    rw [card_filter]
    refine sum_congr rfl fun u hu => ?_
    have h := (degIn_mono (G := G) (show keep (J \ Q) X ⊆ J \ Q from sdiff_subset) u).trans (a.cap hu)
    split <;> omega
  rw [eq]
  have := o.best _ n
  omega

/-- In the non-removable case all five other members have exterior
links to the largest A-optimum. Thus B ≥ A+3 in undoubled units. -/
theorem heavy (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Peak G J X)
    (hr : r ∈ Q) (hn : r ∉ removable G J 5) : score G (J \ Q) Z + 40 ≤ score G J X := by
  have h := b.best _ (a.at_full.mpr o.nodes)
  rw [a.fullScore o.nodes] at h
  have := a.toUniqueSix.five_links o hr hn
  omega

theorem all_omit (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Peak G J X)
    (lt : score G J X < score G (J \ Q) Z + 40) : Q ⊆ removable G J 5 :=
  fun _ hr => Classical.byContradiction fun hn => lt.not_ge (a.heavy o b hr hn)

theorem many (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Peak G J X)
    (hn : ¬ ColOn G J 5) (hy : y ∈ removable G J 5)
    (gt : score G (J \ Q) Z + 34 < score G J X) :
    3 ≤ (essential G J Q X ∩ removable G J 5).card := by
  have p := a.essential_count o.toPeak (a.at_full.mp b.nodes)
  by_cases lt : score G J X < score G (J \ Q) Z + 40
  · have s : essential G J Q X ⊆ removable G J 5 :=
      (filter_subset ..).trans (a.all_omit o b lt)
    rw [inter_eq_left.mpr s]; omega
  · have e := six_removable hn hy (a.delta _ (mem_removable.mp hy).1) a.sub a.six
    have := (card_le_card (sdiff_subset_sdiff (show essential G J Q X ⊆ Q from
      filter_subset ..) (Subset.rfl (s := removable G J 5)))).trans e
    have := card_sdiff_add_card_inter (essential G J Q X) (removable G J 5)
    omega

theorem essential_on_peak (a : Whole G J Q) (b : Inner G J X) (hr : r ∈ essential G J Q X)
    (p : Peak G J Y) :
    score G (J.erase r) Y + 12 = score G J X := by
  obtain ⟨h,t⟩ := mem_essential.mp hr
  have hy : r ∈ essential G J Q Y :=
    mem_essential.mpr ⟨h,t.trans_le (degIn_mono (keep_anti _ (b.ge p)) _)⟩
  have e := a.retainScore h (a.at_full.mp p.nodes)
  rw [a.essential_link hy,p.eq b.toPeak] at e
  omega

theorem essential_upper (a : Whole G J Q) (b : Inner G J X) (hr : r ∈ essential G J Q X)
    (n : Nodes G (J \ Q) Y) :
    score G (J.erase r) Y + 12 ≤ score G J X := by
  by_cases eq : score G J X = score G J Y
  · exact (a.essential_on_peak b hr (show Peak G J Y from
      ⟨a.at_full.mpr n,fun T h => (b.best _ h).trans eq.le⟩)).le
  have := b.best _ (a.at_full.mpr n)
  have := a.retainScore (mem_essential.mp hr).1 n
  have := even_score G J X
  have := even_score G J Y
  omega

theorem cases_nodes (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J.erase r) W) :
    Nodes G (J \ Q) W ∨ ∃ T, Nodes G (J \ Q) T ∧ W = insert (Q.erase r) T := by
  by_cases h : Q.erase r ∈ W
  · exact Or.inr ⟨W.erase (Q.erase r),a.at_erase hr (n.mono (erase_subset ..))
      (notMem_erase _ _), (insert_erase h).symm⟩
  exact Or.inl (a.at_erase hr n h)

/-- When B>A an essential omission retains the five-clique,
with exactly the markings of the largest B-optimum. -/
theorem retain (a : Whole G J Q) (o : Marks G (J \ Q) Z)
    (b : Inner G J X) (p : Marks G J Y)
    (gt : score G (J \ Q) Z + 34 < score G J X) (hr : r ∈ essential G J Q X) :
    Marks G (J.erase r) Y := by
  have h := (mem_essential.mp hr).1
  have cap : ∀ W, Nodes G (J.erase r) W → score G (J.erase r) W + 12 ≤ score G J X := by
    intro W n
    rcases a.cases_nodes h n with nw|⟨T,nt,rfl⟩
    · exact a.essential_upper b hr nw
    rw [a.deleteScore h nt]
    have := o.best _ nt
    have := even_score G J X
    have := even_score G (J \ Q) Z
    omega
  have e := a.essential_on_peak b hr p.toPeak
  have peak : Peak G (J.erase r) Y :=
    ⟨a.extend h (a.at_full.mp p.nodes),fun W n => by have := cap W n; omega⟩
  refine ⟨peak,fun W pw => ?_⟩
  have sub := p.le b.toPeak
  have g : r ∈ essential G J Q Y := mem_essential.mpr
    ⟨h,(mem_essential.mp hr).2.trans_le (degIn_mono (keep_anti _ sub) _)⟩
  let T := Y ∩ W
  have tp : Peak G (J.erase r) T := (peak.lattice pw).1
  have j : T ⊆ Y := inter_subset_left
  have hT := (a.at_full.mp p.nodes).mono j
  have htr := a.essential_link (X := T) (r := r) (mem_essential.mpr
    ⟨h,(mem_essential.mp g).2.trans_le (degIn_mono (keep_anti _ j) _)⟩)
  have te := a.retainScore h hT
  have := tp.eq peak
  have pp : Peak G J T :=
    ⟨a.at_full.mpr hT,fun A n => by have := b.best _ n; omega⟩
  exact (p.few T pp).trans (card_le_card inter_subset_right)

end Whole
end BK9.Reverse
