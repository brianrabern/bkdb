import WingPalettes

/-! # A353 v2 III §3, a common exterior neighbour at the shared edge -/

open Finset
namespace BK9.V3.Tips
open Reverse MuleLists MuleLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B : Finset V} {u v x y z w : V}

namespace Wings

/-- Given one contact of each of two centre vertices, these two exterior
vertices must coincide or be given different colours in some repeat test. -/
theorem separate (s : Wings G A B) (m : Minimum G) (hu : u ∈ A \ B) (hv : v ∈ B \ A)
    (hx : x ∈ A ∩ B) (hy : y ∈ A ∩ B)
    (hz : z ∈ anchors G (off A B) x) (hw : w ∈ anchors G (off A B) y) (ne : z ≠ w) :
    ∃ c, Good G c (off A B) ∧ c z ≠ c w ∧
      ∃ a < 8, a ∉ seen G c (off A B) u ∧ a ∉ seen G c (off A B) v := by
  let S := off A B ∪ {u,v}
  obtain ⟨ua, ub⟩ := mem_sdiff.mp hu
  obtain ⟨vb, va⟩ := mem_sdiff.mp hv
  have uv : u ≠ v := fun e => ub (e.symm ▸ vb)
  have disj : Disjoint (off A B) {u,v} := by simp [off, ua, vb]
  have sub : S ⊆ univ \ (A ∩ B) := by
    rw [← split]
    exact union_subset_union (Subset.refl _) (insert_subset (left_mem hu)
      (singleton_subset_iff.mpr (right_mem hv)))
  have cap (q r) (i : q ∈ A ∩ B) (e : G.Adj q r) : degIn G S r ≤ 8 := by
    have lo := le_degIn_of_subset (G := G) (v := r)
      (singleton_subset_iff.mpr i) (by simpa using e.symm)
    rw [card_singleton] at lo
    have := deg_compl m.childMinimal (A ∩ B) r
    have := degIn_mono (G := G) sub r
    omega
  have pair : degIn G {u,v} u = 0 ∧ degIn G {u,v} v = 0 := by
    have n := s.apart u hu v hv
    have n' : ¬ G.Adj v u := fun f => n f.symm
    simp [degIn, anchors, filter_insert, filter_singleton, n, n']
  have cost : (anchors G S u ∪ anchors G S v).card ≤ 9 := by
    have l := wing_cost m s.five ua B
    have r := wing_cost m s.six vb A
    rw [union_comm] at r
    refine (card_union_le ..).trans ?_
    change degIn G S u + degIn G S v ≤ 9
    unfold S
    rw [degIn_union disj, degIn_union disj, pair.1, pair.2]
    unfold off
    omega
  obtain ⟨zi, ze⟩ := mem_anchors.mp hz
  obtain ⟨wi, we⟩ := mem_anchors.mp hw
  have zd := insert_subset zi (singleton_subset_iff.mpr wi)
  obtain ⟨c, h1, h2, diff, same⟩ := m.childMinimal.exists_ne_eq
    (R := S) (mem_union_left _ zi) (mem_union_left _ wi)
    (by simp [S] : u ∈ S) (by simp [S] : v ∈ S) ne uv (disj.mono_left zd)
    (s.apart u hu v hv) (cap x z hx ze) (cap y w hy we) cost
  have good : Good G c S := ⟨h1, h2⟩
  refine ⟨c, good.mono subset_union_left, diff, c u, h1 _ (by simp [S]), ?_, ?_⟩
  · intro i
    obtain ⟨t, ht, e, eq⟩ := mem_seen.mp i
    exact h2 u (by simp [S]) t (mem_union_left _ ht) e eq.symm
  · intro i
    obtain ⟨t, ht, e, eq⟩ := mem_seen.mp i
    exact h2 v (by simp [S]) t (mem_union_left _ ht) e (eq.trans same).symm

theorem common_neighbor (s : Wings G A B) (m : Minimum G) (two : (A ∩ B).card = 2) :
    ∃ z ∈ off A B, ∀ t ∈ A ∩ B, anchors G (off A B) t = {z} := by
  have := s.numbers
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (A \ B).card by omega)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (B \ A).card by omega)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  have unique (t : V) (i : t ∈ A ∩ B) : ∃ z, anchors G (off A B) t = {z} :=
    card_eq_one.mp (by change degIn G (off A B) t = 1; rw [s.center_count m i, two])
  obtain ⟨z, zx⟩ := unique x hx
  have hz : z ∈ anchors G (off A B) x := by rw [zx]; simp
  refine ⟨z, (mem_anchors.mp hz).1, ?_⟩
  intro y hy
  obtain ⟨w, wy⟩ := unique y hy
  by_cases ne : z = w
  · rw [ne, wy]
  have hw : w ∈ anchors G (off A B) y := by rw [wy]; simp
  obtain ⟨c, hc, diff, a, ha, au, av⟩ := s.separate m hu hv hx hy hz hw ne
  obtain ⟨C, _, _, rows⟩ := s.palette m hc hu hv ha au av
  have eq := (rows x hx).1.trans (rows y hy).1.symm
  simp [seen, zx, wy, diff] at eq

end Wings

theorem shared_edge_neighbor (m : Minimum G) (h : G.IsNClique 5 A) (k : G.IsNClique 6 B)
    (two : (A ∩ B).card = 2) :
    ∃ z ∈ off A B, ∀ t ∈ A ∩ B, anchors G (off A B) t = {z} :=
  Wings.common_neighbor ⟨h, k, two.ge, by omega,
    fun _ i _ j => anticomplete_two m h k two i j⟩ m two

end BK9.V3.Tips
