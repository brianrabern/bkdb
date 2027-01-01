import SinkSimultaneous
import Hyper.Hall

/-! # Two contacts in a low component can be separated in colour -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H D A U : Finset V} {z w : V} {a : ℕ} {c : V → ℕ}

omit [DecidableRel G.Adj] in
/-- Stop at the first other marked vertex. Only connectivity of the
visited set matters, so we do not need an induced path. -/
theorem contact_segment (p : Reach G D z w) (zd : z ∈ D)
    (wa : w ∈ A) (ne : w ≠ z) :
    ∃ y ∈ A, y ≠ z ∧ ∃ U ⊆ D, z ∈ U ∧ y ∈ U ∧ ConnOn G U ∧
      ∀ v ∈ U, v ∈ A → v = z ∨ v = y := by
  let L := D.filter fun v => v = z ∨ v ∉ A
  have zl : z ∈ L := mem_filter.mpr ⟨zd,.inl rfl⟩
  have cross : ∃ u, Reach G L z u ∧ ∃ y ∈ D, G.Adj u y ∧ y ∉ L := by
    by_contra! no
    have lift (v) (r : Reach G D z v) : Reach G L z v := by
      induction r with
      | refl => exact .refl
      | tail _ e ih => exact .tail ih ⟨e.1,no _ ih _ e.2 e.1⟩
    exact ((mem_filter.mp (Reach.mem (lift _ p) zl)).2.resolve_left ne) wa
  obtain ⟨u,r,y,k,e,g⟩ := cross
  have n : y ≠ z := fun eq => g (eq.symm ▸ zl)
  have ya : y ∈ A := by_contra fun h => g (mem_filter.mpr ⟨k,.inr h⟩)
  let B := L.filter (Reach G L z)
  have sub : B ⊆ L := filter_subset ..
  have zb : z ∈ B := mem_filter.mpr ⟨zl,.refl⟩
  have walk (v) (q : Reach G L z v) : Reach G B z v := by
    induction q with
    | refl => exact .refl
    | tail t h ih => exact .tail ih ⟨h.1,mem_filter.mpr ⟨h.2,.tail t h⟩⟩
  have j : B ⊆ insert y B := subset_insert ..
  refine ⟨y,ya,n,insert y B,insert_subset k (sub.trans (filter_subset ..)),j zb,
    mem_insert_self ..,connOn_of_root (j zb) ?_,?_⟩
  · intro v h
    rcases mem_insert.mp h with rfl|l
    · exact .tail (Reach.mono (walk _ r) j) ⟨e,mem_insert_self ..⟩
    exact Reach.mono (walk _ (mem_filter.mp l).2) j
  intro v h k'
  rcases mem_insert.mp h with rfl|l
  · exact .inr rfl
  exact .inl ((mem_filter.mp (sub l)).2.resolve_right (not_not.mpr k'))

/-- After removing the row, both endpoints have a spare colour.
Spend the first to forbid its old colour and finish at the second. -/
theorem contact_change (p : Reach G D z w) (sub : D ⊆ H) (zd : z ∈ D)
    (za : z ∈ A) (wa : w ∈ A) (ne : w ≠ z)
    (cap : ∀ v ∈ D, degIn G H v ≤ 4)
    (extra : ∀ v ∈ D, v ∈ A → degIn G H v < 4)
    (paint : FourOn G H c) (same : ∀ v ∈ A, c v = a) :
    ∃ y ∈ A, ∃ d, FourOn G H d ∧ d z ≠ a ∧
      ∀ v ∈ A, v ≠ z → v ≠ y → d v = a := by
  obtain ⟨y,ya,n,U,ud,zu,yu,conn,only⟩ := contact_segment p zd wa ne
  let L := fun v : V => if v = z then (range 4).erase a else range 4
  have enough (v) (k : v ∈ U) : degIn G H v ≤ (L v).card := by
    by_cases h : v = z
    · subst v
      have g := extra z zd za
      simp only [L,↓reduceIte]
      have le := card_le_card (show range 4 ⊆ insert a ((range 4).erase a) from
        fun x l => by by_cases e : x = a <;> simp [e,l])
      have := card_insert_le a ((range 4).erase a)
      rw [card_range] at le
      omega
    simpa [L,h] using cap v (ud k)
  have uh := ud.trans sub
  have lt : degIn G U y < (left G H U L c y).card := by
    have l := le_card_sdiff ((anchors G (H \ U) y).image c) (L y)
    have g : ((anchors G (H \ U) y).image c).card ≤ degIn G (H \ U) y := card_image_le
    have f := degIn_union (G := G) (disjoint_sdiff (s := U) (t := H)) y
    rw [union_sdiff_of_subset uh] at f
    have := extra y (ud yu) ya
    have j : (L y).card = 4 := by simp [L,n]
    unfold GallaiForest.left
    omega
  obtain ⟨d,h,t⟩ := listCol_of_surplus conn (fun v k => card_left (G := G)
    (L := L) uh c (enough v k)) yu lt
  let f := fun v => if v ∈ U then d v else c v
  have out (v) (k : v ∈ H) (l : v ∉ U) (u) (i : u ∈ U) (e : G.Adj u v) :
      d u ≠ c v := fun eq => (mem_sdiff.mp (h u i)).2
        (mem_image.mpr ⟨v,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨k,l⟩,e⟩,eq.symm⟩)
  refine ⟨y,ya,f,⟨?_,?_⟩,?_,?_⟩
  · intro v k
    by_cases i : v ∈ U
    · have b := (mem_sdiff.mp (h v i)).1
      have r : L v ⊆ range 4 := by unfold L; split; exact erase_subset ..; exact Subset.rfl
      simpa [f,i] using mem_range.mp (r b)
    simpa [f,i] using paint.bound v k
  · intro v k u l e
    unfold f
    split_ifs with i j j
    · exact t v i u j e
    · exact out u l j v i e
    · exact (out v k i u j e.symm).symm
    exact paint.valid v k u l e
  · have h' := (mem_sdiff.mp (h z zu)).1
    simp only [L,↓reduceIte] at h'
    simpa [f,zu] using (mem_erase.mp h').1
  intro v k i j
  have off : v ∉ U := fun l => j ((only v l k).resolve_left i)
  simp [f,off,same v k]

#print axioms contact_change
end ThreeEdges.Support.Policy
