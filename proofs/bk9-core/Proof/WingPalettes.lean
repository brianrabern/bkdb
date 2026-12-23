import WingEdges

/-! # A353 v2 III §3, common exterior palettes after a cross repeat -/

open Finset
namespace BK9.V3.Tips
open Reverse MuleLists MuleLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B : Finset V} {v u z : V} {c : V → ℕ}

structure Wings (G : SimpleGraph V) (A B : Finset V) : Prop where
  five : G.IsNClique 5 A
  six : G.IsNClique 6 B
  low : 2 ≤ (A ∩ B).card
  high : (A ∩ B).card ≤ 3
  apart : ∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.Adj u v

def wing (A B : Finset V) := (A ∪ B) \ (A ∩ B)
def off (A B : Finset V) := univ \ (A ∪ B)

namespace Wings

omit [Fintype V] [DecidableRel G.Adj] in
theorem numbers (s : Wings G A B) :
    (A ∪ B).card + (A ∩ B).card = 11 ∧
    (wing A B).card + 2 * (A ∩ B).card = 11 ∧
    (A \ B).card + (A ∩ B).card = 5 ∧ (B \ A).card + (A ∩ B).card = 6 := by
  have n := card_union_add_card_inter A B
  rw [s.five.card_eq, s.six.card_eq] at n
  have k := card_sdiff_add_card_eq_card (show A ∩ B ⊆ A ∪ B from
    inter_subset_left.trans subset_union_left)
  refine ⟨n, by unfold wing; omega, (card_sdiff_add_card_inter A B).trans s.five.card_eq, ?_⟩
  rw [inter_comm]
  exact (card_sdiff_add_card_inter B A).trans s.six.card_eq

omit [DecidableRel G.Adj] in
theorem split : off A B ∪ wing A B = univ \ (A ∩ B) := by
  ext t
  simp [off, wing]
  tauto

omit [Fintype V] [DecidableRel G.Adj] in
theorem left_mem (hu : u ∈ A \ B) : u ∈ wing A B := by
  obtain ⟨i, j⟩ := mem_sdiff.mp hu
  simp [wing, i, j]

omit [Fintype V] [DecidableRel G.Adj] in
theorem right_mem (hv : v ∈ B \ A) : v ∈ wing A B := by
  obtain ⟨i, j⟩ := mem_sdiff.mp hv
  simp [wing, i, j]

theorem center_cap (s : Wings G A B) (m : Minimum G) (hz : z ∈ A ∩ B) :
    degIn G (off A B) z ≤ (A ∩ B).card - 1 := by
  have deg := deg_compl m.childMinimal (A ∪ B) z
  have lo := le_degIn_of_subset (G := G) (v := z) (erase_subset z (A ∪ B))
    (fun _ i => inter_full s.five s.six hz (mem_erase.mp i).2 (mem_erase.mp i).1)
  rw [card_erase_of_mem (mem_union_left _ (mem_inter.mp hz).1)] at lo
  have := s.numbers.1
  unfold off
  omega

theorem wing_cap (s : Wings G A B) (m : Minimum G) (hv : v ∈ wing A B) :
    degIn G (univ \ (A ∩ B)) v ≤ 7 := by
  have d := deg_compl m.childMinimal (A ∩ B) v
  obtain ⟨i,j⟩ := mem_sdiff.mp hv
  have lo := le_degIn_of_subset (G := G) (v := v) (Subset.refl (A ∩ B))
    (fun _ k => (inter_full s.five s.six k i (fun e => j (e.symm ▸ k))).symm)
  have := s.low
  omega

/-- If two wing vertices share a colour, Hall failure on the centre forces
the same t−1 exterior colours on each centre row, all off the wing palette. -/
theorem common (s : Wings G A B) (m : Minimum G) (hc : Good G c (univ \ (A ∩ B)))
    (hu : u ∈ wing A B) (hv : v ∈ wing A B) (ne : u ≠ v) (same : c u = c v) :
    ∃ C : Finset ℕ, C.card = (A ∩ B).card - 1 ∧ Disjoint C ((wing A B).image c) ∧
      ∀ z ∈ A ∩ B, seen G c (off A B) z = C ∧ degIn G (off A B) z = C.card ∧
        Set.InjOn c ↑(anchors G (off A B) z) := by
  let T := A ∩ B
  let W := (wing A B).image c
  let L := fun t => range 8 \ (W ∪ seen G c (off A B) t)
  have low : 2 ≤ T.card := s.low
  have wing_bound : W.card + 2 * T.card ≤ 10 := by
    have strict : W.card < (wing A B).card := by
      refine lt_of_le_of_ne card_image_le ?_
      intro eq
      exact ne (card_image_iff.mp eq hu hv same)
    have n : (wing A B).card + 2 * T.card = 11 := s.numbers.2.1
    omega
  have fail : ¬ ∀ S ⊆ T, S.card ≤ (S.biUnion L).card := by
    intro hall
    obtain ⟨f, legal, inj⟩ := Hyper.clique_sdr hall
    apply m.crit.1
    refine BK9.F.fill hc (g := fun i => f i.val)
      (fun i j e => Subtype.ext (inj i.property j.property e)) ?_
    intro i
    obtain ⟨a,b⟩ := mem_sdiff.mp (legal i.val i.property)
    refine mem_sdiff.mpr ⟨a, ?_⟩
    intro bad
    obtain ⟨w, hw, e, eq⟩ := mem_seen.mp bad
    rw [← split] at hw
    apply b
    rcases mem_union.mp hw with r | r
    · exact mem_union_right _ (mem_seen.mpr ⟨w,r,e,eq⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨w,r,eq⟩)
  push Not at fail
  obtain ⟨S, sub, short⟩ := fail
  let P := S.biUnion L
  let C := range 8 \ (W ∪ P)
  have bound := card_le_card sub
  change P.card < S.card at short
  have lower : T.card - 1 ≤ C.card := by
    have h := le_card_sdiff (W ∪ P) (range 8)
    rw [card_range] at h
    have := card_union_le W P
    unfold C
    omega
  have incl (t) (i : t ∈ S) : C ⊆ seen G c (off A B) t := by
    intro d hd
    obtain ⟨e,n⟩ := mem_sdiff.mp hd
    by_contra bad
    have j : d ∈ L t := mem_sdiff.mpr ⟨e, fun h =>
      (mem_union.mp h).elim (fun f => n (mem_union_left _ f)) bad⟩
    exact n (mem_union_right _ (mem_biUnion.mpr ⟨t,i,j⟩))
  obtain ⟨t, i⟩ := card_pos.mp (show 0 < S.card by omega)
  have upper : C.card ≤ T.card - 1 :=
    (card_le_card (incl t i)).trans ((card_seen_le _ _ _).trans (s.center_cap m (sub i)))
  have all : S = T := by
    have h := le_card_sdiff (W ∪ P) (range 8)
    rw [card_range] at h
    have := card_union_le W P
    unfold C at upper
    exact eq_of_subset_of_card_le sub (by omega)
  refine ⟨C, le_antisymm upper lower, disjoint_left.mpr
    (fun _ i j => (mem_sdiff.mp i).2 (mem_union_left _ j)), ?_⟩
  intro z hz
  have sub' := incl z (all.symm ▸ hz)
  have lb := card_le_card sub'
  have ub := card_seen_le (G := G) c (off A B) z
  have cap : degIn G (off A B) z ≤ T.card - 1 := s.center_cap m hz
  refine ⟨(eq_of_subset_of_card_le sub' (by omega)).symm, by omega, card_image_iff.mp ?_⟩
  change (seen G c (off A B) z).card = degIn G (off A B) z
  omega

/-- Greedy completion of the wings from any already coloured subset. -/
theorem finish (s : Wings G A B) (m : Minimum G) {S : Finset V}
    (sub : off A B ⊆ S) (small : S ⊆ univ \ (A ∩ B)) (hc : Good G c S) :
    ∃ d, (∀ v ∈ S, d v = c v) ∧ Good G d (univ \ (A ∩ B)) := by
  have eq : S ∪ ((univ \ (A ∩ B)) \ S) = univ \ (A ∩ B) := by
    rw [union_comm, sdiff_union_of_subset small]
  obtain ⟨d, agree, good⟩ := extend_greedy hc (sdiff_disjoint (s := S) (t := univ \ (A ∩ B)))
    (by
      intro w i
      rw [eq]
      apply s.wing_cap m
      obtain ⟨j,k⟩ := mem_sdiff.mp i
      rw [← split] at j
      exact (mem_union.mp j).resolve_left (fun e => k (sub e)))
  rw [eq] at good
  exact ⟨d, agree, good⟩

/-- Read off a common palette on centre rows directly in an exterior
colouring where a repeated cross colour is available. -/
theorem palette (s : Wings G A B) (m : Minimum G) (hc : Good G c (off A B))
    (hu : u ∈ A \ B) (hv : v ∈ B \ A) {a : ℕ} (ha : a < 8)
    (au : a ∉ seen G c (off A B) u) (av : a ∉ seen G c (off A B) v) :
    ∃ C : Finset ℕ, C.card = (A ∩ B).card - 1 ∧ a ∉ C ∧
      ∀ z ∈ A ∩ B, seen G c (off A B) z = C ∧ degIn G (off A B) z = C.card ∧
        Set.InjOn c ↑(anchors G (off A B) z) := by
  obtain ⟨ua, ub⟩ := mem_sdiff.mp hu
  obtain ⟨vb, va⟩ := mem_sdiff.mp hv
  have ne : u ≠ v := fun e => ub (e.symm ▸ vb)
  obtain ⟨g, agree, good, gu, gv⟩ := colour_pair hc
    (show u ∉ off A B by simp [off,ua]) (show v ∉ off A B by simp [off,vb])
    ne (s.apart u hu v hv) ha au av
  obtain ⟨d, keep, ok⟩ := s.finish m subset_union_left
    (by
      rw [← split]
      exact union_subset_union (Subset.refl _)
        (insert_subset (left_mem hu) (singleton_subset_iff.mpr (right_mem hv)))) good
  have du : d u = a := (keep _ (by simp)).trans gu
  have dv : d v = a := (keep _ (by simp)).trans gv
  obtain ⟨C, n, diff, rows⟩ := s.common m ok (left_mem hu) (right_mem hv) ne (du.trans dv.symm)
  have same (w) (i : w ∈ off A B) : d w = c w :=
    (keep _ (mem_union_left _ i)).trans (agree _ i)
  refine ⟨C, n, fun i => disjoint_left.mp diff i (mem_image.mpr ⟨u,left_mem hu,du⟩), ?_⟩
  intro z hz
  obtain ⟨eq, count, inj⟩ := rows z hz
  have seenEq : seen G c (off A B) z = seen G d (off A B) z :=
    Finset.image_congr (fun _ i => (same _ (mem_anchors.mp i).1).symm)
  refine ⟨seenEq.trans eq, count, ?_⟩
  intro x i y j e
  exact inj i j ((same _ (mem_anchors.mp i).1).trans (e.trans (same _ (mem_anchors.mp j).1).symm))

/-- An arbitrary cross pair can be prescribed in some exterior colouring. -/
theorem repeat_pair (s : Wings G A B) (m : Minimum G) (hu : u ∈ A \ B) (hv : v ∈ B \ A) :
    ∃ c, Good G c (off A B) ∧ ∃ a < 8, a ∉ seen G c (off A B) u ∧ a ∉ seen G c (off A B) v := by
  have l := wing_cost m s.five (mem_sdiff.mp hu).1 B
  have r := wing_cost m s.six (mem_sdiff.mp hv).1 A
  rw [union_comm] at r
  obtain ⟨ua, ub⟩ := mem_sdiff.mp hu
  obtain ⟨vb, va⟩ := mem_sdiff.mp hv
  have ne : u ≠ v := fun e => ub (e.symm ▸ vb)
  obtain ⟨c, good, same⟩ := merge_pair m.childMinimal
    (show u ∉ off A B by simp [off,ua]) (show v ∉ off A B by simp [off,vb])
    ne (s.apart u hu v hv) (nb_pair_le.trans (by unfold off; omega))
  refine ⟨c, good.mono subset_union_left, c u, good.1 _ (by simp), ?_, ?_⟩
  · intro i
    obtain ⟨z, hz, e, eq⟩ := mem_seen.mp i
    exact good.2 u (by simp) z (mem_union_left _ hz) e eq.symm
  · intro i
    obtain ⟨z, hz, e, eq⟩ := mem_seen.mp i
    exact good.2 v (by simp) z (mem_union_left _ hz) e (eq.trans same).symm

theorem center_count (s : Wings G A B) (m : Minimum G) (hz : z ∈ A ∩ B) :
    degIn G (off A B) z = (A ∩ B).card - 1 := by
  have := s.numbers
  have := s.high
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (A \ B).card by omega)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (B \ A).card by omega)
  obtain ⟨c, hc, a, ha, au, av⟩ := s.repeat_pair m hu hv
  obtain ⟨C, sz, _, rows⟩ := s.palette m hc hu hv ha au av
  exact (rows z hz).2.1.trans sz

end Wings
end BK9.V3.Tips
