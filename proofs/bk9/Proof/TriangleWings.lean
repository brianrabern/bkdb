import WingStar

/-! # A353 v2 III §3, exterior contacts at the shared triangle -/

open Finset
namespace BK9.V3.Tips
open Reverse MuleLists MuleLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B S : Finset V} {u v z w t x y : V}

theorem deleted_neighbors (m : Minimum G) (sub : S ⊆ univ \ A)
    (all : ∀ x ∈ A, G.Adj z x) : degIn G S z + A.card ≤ 9 := by
  have lo := le_degIn_of_subset (G := G) (v := z) (Subset.refl _) all
  exact (Nat.add_le_add (degIn_mono sub _) lo).trans (deg_compl m.childMinimal A z)

namespace Wings

theorem misses_triangle (s : Wings G A B) (m : Minimum G) (three : (A ∩ B).card = 3)
    (hz : z ∈ off A B) : ∃ t ∈ A ∩ B, ¬ G.Adj z t := by
  by_contra! full
  have sub : A ∩ B ⊆ insert z (A ∪ B) :=
    inter_subset_left.trans (subset_union_left.trans (subset_insert ..))
  have n := BK9.F.Parts.small m sub three.ge (by
    intro t i w j ne
    rcases mem_insert.mp j with rfl | j
    · exact (full _ i).symm
    exact inter_full s.five s.six i j ne)
  rw [card_insert_of_notMem (mem_sdiff.mp hz).2] at n
  have := s.numbers.1
  omega

/-- One star deals both with a contact shared by two centre rows and with a
contact that also sees a wing. Choose a repeat avoiding the extra incidence. -/
theorem only_center (s : Wings G A B) (m : Minimum G) (three : (A ∩ B).card = 3)
    (hx : x ∈ A ∩ B) (hz : z ∈ anchors G (off A B) x) :
    anchors G (A ∪ B) z = {x} := by
  obtain ⟨out, xz⟩ := mem_anchors.mp hz
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    (mem_anchors.mpr ⟨mem_union_left _ (mem_inter.mp hx).1, xz.symm⟩))
  intro y hy
  rw [mem_singleton]
  by_contra ny
  obtain ⟨inside, zy⟩ := mem_anchors.mp hy
  obtain ⟨t, ht, miss⟩ := s.misses_triangle m three out
  let X := anchors G (off A B) t
  have count : X.card = 2 := (s.center_count m ht).trans (by rw [three])
  have sub : X ⊆ off A B := fun _ h => (mem_anchors.mp h).1
  have zn : z ∉ X := fun i => miss (mem_anchors.mp i).2.symm
  have ns := s.numbers
  have choose (D : Finset V) (n : 2 ≤ D.card) : ∃ v ∈ D, v ≠ y := by
    obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp n
    by_cases h : i = y
    · exact ⟨j,hj,h ▸ ne.symm⟩
    exact ⟨i,hi,h⟩
  obtain ⟨u, hu, uy⟩ := choose (A \ B) (by omega)
  obtain ⟨v, hv, vy⟩ := choose (B \ A) (by omega)
  obtain ⟨ua, ub⟩ := mem_sdiff.mp hu
  obtain ⟨vb, va⟩ := mem_sdiff.mp hv
  have uv : u ≠ v := fun f => ub (f.symm ▸ vb)
  let D := off A B ∪ {u,v}
  have avoid (r : V) (i : r ∈ A ∩ B) : r ∉ D := by
    have j := mem_inter.mp i
    simp [D, off, j.1, show r ≠ u from fun e => ub (e ▸ j.2),
      show r ≠ v from fun e => va (e ▸ j.1)]
  have yn : y ∉ D := by simp [D, off, inside, uy.symm, vy.symm]
  have center : degIn G D z + X.card ≤ 9 := by
    rw [count, ← card_pair (Ne.symm ny)]
    apply deleted_neighbors m
    · intro r i
      exact mem_sdiff.mpr ⟨mem_univ _, fun e => (mem_insert.mp e).elim
        (fun f => avoid _ hx (f ▸ i)) (fun f => yn (mem_singleton.mp f ▸ i))⟩
    · intro r i
      simp only [mem_insert, mem_singleton] at i
      rcases i with rfl | rfl
      · exact xz.symm
      · exact zy
  have leaves (r) (i : r ∈ X) : degIn G D r ≤ 8 := by
    have h := deleted_neighbors m (G := G) (z := r) (A := {t}) (S := D)
      (fun _ j => mem_sdiff.mpr ⟨mem_univ _, fun k => avoid t ht (mem_singleton.mp k ▸ j)⟩)
      (by simpa using (mem_anchors.mp i).2.symm)
    rw [card_singleton] at h
    omega
  have l := wing_cost m s.five ua B
  have r := wing_cost m s.six vb A
  rw [union_comm] at r
  obtain ⟨c, hc, diff, a, ha, au, av⟩ := repeat_and_star m
    (show u ∉ off A B by simp [off,ua]) (show v ∉ off A B by simp [off,vb])
    uv (s.apart u hu v hv) (by unfold off; omega) (by unfold off; omega)
    (by unfold off; omega) out sub zn count.le center leaves
  obtain ⟨C, _, _, rows⟩ := s.palette m hc hu hv ha au av
  have eq := (rows x hx).1.trans (rows t ht).1.symm
  have hit : c z ∈ seen G c (off A B) t := eq ▸ (mem_image_of_mem c hz)
  obtain ⟨w, i, same⟩ := mem_image.mp hit
  exact diff w i same.symm

theorem separate_rows (s : Wings G A B) (m : Minimum G) (three : (A ∩ B).card = 3)
    (hx : x ∈ A ∩ B) (hy : y ∈ A ∩ B) (xy : x ≠ y)
    (hz : z ∈ anchors G (off A B) x) (hw : w ∈ anchors G (off A B) y) :
    z ≠ w ∧ ¬ G.Adj z w := by
  have disj (v) (i : v ∈ anchors G (off A B) y) : z ≠ v := by
    rintro rfl
    have eq := (s.only_center m three hx hz).symm.trans (s.only_center m three hy i)
    exact xy (singleton_inj.mp eq)
  refine ⟨disj _ hw, ?_⟩
  intro e
  have two : (anchors G (off A B) y).card = 2 :=
    (s.center_count m hy).trans (by rw [three])
  obtain ⟨q, i⟩ := card_pos.mp
    (show 0 < ((anchors G (off A B) y).erase w).card by
      rw [card_erase_of_mem hw, two]; decide)
  obtain ⟨qw, hq⟩ := mem_erase.mp i
  have n := s.numbers
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (A \ B).card by omega)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (B \ A).card by omega)
  obtain ⟨c, hc, diff, a, ha, au, av⟩ := s.separate m hu hv hx hy hz hq (disj _ hq)
  obtain ⟨C, _, _, rows⟩ := s.palette m hc hu hv ha au av
  have eq := (rows x hx).1.trans (rows y hy).1.symm
  have hit : c z ∈ seen G c (off A B) y := eq ▸ (mem_image_of_mem c hz)
  obtain ⟨r, hr, same⟩ := mem_image.mp hit
  have pair := eq_of_subset_of_card_le (insert_subset hq (singleton_subset_iff.mpr hw))
    (by rw [two, card_pair qw])
  rw [← pair, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact diff same.symm
  · exact hc.2 z (mem_anchors.mp hz).1 _ (mem_anchors.mp hw).1 e same.symm

end Wings

/-- The six exterior ends of the common triangle are all distinct, only see
their own centre in the display and are anticomplete across different rows. -/
theorem triangle_wings (m : Minimum G) (h : G.IsNClique 5 A) (k : G.IsNClique 6 B)
    (three : (A ∩ B).card = 3) (small : ¬ HasSeven G (A ∪ B)) :
    (∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ G.Adj u v) ∧
    (∀ t ∈ A ∩ B, degIn G (off A B) t = 2 ∧
      ∀ z ∈ anchors G (off A B) t, anchors G (A ∪ B) z = {t}) ∧
    (nb G (off A B) (A ∩ B)).card = 6 ∧
    ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ≠ y →
      ∀ z ∈ anchors G (off A B) x, ∀ w ∈ anchors G (off A B) y, z ≠ w ∧ ¬ G.Adj z w := by
  have s : Wings G A B := ⟨h,k,by omega,three.le,
    fun _ i _ j e => small (seven_of_cross_three m h k three i j e)⟩
  have count (t) (i : t ∈ A ∩ B) : degIn G (off A B) t = 2 :=
    (s.center_count m i).trans (by rw [three])
  refine ⟨s.apart, fun t i => ⟨count _ i, fun _ j => s.only_center m three i j⟩,
    ?_, fun _ i _ j ne _ a _ b => s.separate_rows m three i j ne a b⟩
  unfold nb
  rw [card_biUnion]
  · change (∑ x ∈ A ∩ B, degIn G (off A B) x) = 6
    rw [sum_const_nat (m := 2) count, three]
  intro x i y j ne
  exact disjoint_left.mpr fun z a b => (s.separate_rows m three i j ne a b).1 rfl

end BK9.V3.Tips
