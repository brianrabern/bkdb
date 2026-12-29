import PaletteCut
import Hyper.Hall

/-! # One Hall obstruction for every blocked addition to a clique -/
namespace ThreeEdges.Palette
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R I T Z : Finset V} {n : ℕ} {c : V → ℕ} {L : V → Finset ℕ}

/-- A set whose lists are confined to the colours it already uses. -/
def TightOn (L : V → Finset ℕ) (c : V → ℕ) (T : Finset V) :=
  ∀ v ∈ T, L v ⊆ T.image c

theorem TightOn.union {A B : Finset V}
    (h : TightOn L c A) (g : TightOn L c B) : TightOn L c (A ∪ B) := by
  intro v hv
  rcases mem_union.mp hv with a|b
  · exact (h v a).trans (image_mono c subset_union_left)
  exact (g v b).trans (image_mono c subset_union_right)

theorem common_tight (legal : ∀ v ∈ R, c v ∈ L v) (inj : Set.InjOn c ↑R)
    (bad : ∀ i ∈ I, ¬ ∃ f : V → ℕ, (∀ v ∈ insert i R, f v ∈ L v) ∧
      Set.InjOn f ↑(insert i R)) :
    ∃ T ⊆ R, TightOn L c T ∧ ∀ i ∈ I, L i ⊆ T.image c := by
  classical
  let H := R.powerset.filter (TightOn L c)
  obtain ⟨T,h,best⟩ := exists_max_image H card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [TightOn]⟩⟩
  obtain ⟨k,tight⟩ := mem_filter.mp h
  have tr := mem_powerset.mp k
  refine ⟨T,tr,tight,?_⟩
  intro i hi
  have no : ¬ ∀ S ⊆ insert i R, S.card ≤ (S.biUnion L).card :=
    fun hall => bad i hi (Hyper.clique_sdr hall)
  push Not at no
  obtain ⟨S,sub,lt⟩ := no
  let D := S.erase i
  have dr : D ⊆ R := fun v a =>
    (mem_insert.mp (sub (mem_erase.mp a).2)).resolve_left (mem_erase.mp a).1
  have inc : D.image c ⊆ S.biUnion L := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨v,mem_of_mem_erase hv,legal v (dr hv)⟩
  have size := card_image_of_injOn (inj.mono (show (D : Set V) ⊆ R from dr))
  have le := card_le_card inc
  have hit : i ∈ S := by
    by_contra miss
    have eq : D = S := erase_eq_of_notMem miss
    rw [size,eq] at le
    omega
  have d : D.card = S.card - 1 := card_erase_of_mem hit
  have eq : S.biUnion L = D.image c := (eq_of_subset_of_card_le inc (by omega)).symm
  have cover (v) (a : v ∈ S) : L v ⊆ D.image c := by
    rw [← eq]
    exact fun _ h => mem_biUnion.mpr ⟨v,a,h⟩
  have hD : TightOn L c D := fun v a => cover v (mem_of_mem_erase a)
  have big := best (T ∪ D) (mem_filter.mpr
    ⟨mem_powerset.mpr (union_subset tr dr),tight.union hD⟩)
  have full : T ∪ D = T := (eq_of_subset_of_card_le subset_union_left big).symm
  exact (cover i hit).trans (image_mono c (full ▸ (show D ⊆ T ∪ D from subset_union_right)))

/-- Distinct available colours suffice even if the row is not a clique. -/
theorem fill_row (pc : Paint G Z n c) {f : V → ℕ}
    (ok : ∀ v ∈ R, f v ∈ available G Z n v c) (inj : Set.InjOn f ↑R) :
    ColOn G (R ∪ Z) n := by
  classical
  have edge (v) (h : v ∈ R) (u) (k : u ∈ Z) (e : G.Adj v u) : f v ≠ c u :=
    fun eq => (mem_sdiff.mp (ok v h)).2 (mem_image.mpr ⟨u,mem_anchors.mpr ⟨k,e⟩,eq.symm⟩)
  refine ⟨fun v => if v ∈ R then f v else c v,?_,?_⟩
  · intro v h
    dsimp only
    split
    next a => exact mem_range.mp (mem_sdiff.mp (ok v a)).1
    next a => exact pc.1 v ((mem_union.mp h).resolve_left a)
  intro v h u k e
  dsimp only
  split <;> split
  · next a b => exact fun eq => e.ne (inj a b eq)
  · next a b => exact edge _ a _ ((mem_union.mp k).resolve_left b) e
  · next a b => exact (edge _ b _ ((mem_union.mp h).resolve_left a) e.symm).symm
  · next a b => exact pc.2 _ ((mem_union.mp h).resolve_left a) _ ((mem_union.mp k).resolve_left b) e

/-- If no single addition works, the same tight part of the row
accounts for every rejected vertex, regardless of the size of I. -/
theorem common_block (pc : Paint G (R ∪ Z) n c) (inj : Set.InjOn c ↑R)
    (bad : ∀ i ∈ I, ¬ ColOn G (insert i (R ∪ Z)) n) :
    ∃ T ⊆ R, ∀ v ∈ T ∪ I, available G Z n v c ⊆ T.image c := by
  have legal (v) (h : v ∈ R) : c v ∈ available G Z n v c := by
    refine mem_sdiff.mpr ⟨mem_range.mpr (pc.1 v (mem_union_left _ h)),?_⟩
    rintro k
    obtain ⟨u,hu,eq⟩ := mem_image.mp k
    exact pc.2 v (mem_union_left _ h) u (mem_union_right _ (mem_anchors.mp hu).1)
      (mem_anchors.mp hu).2 eq.symm
  have paint : Paint G Z n c := ⟨fun _ h => pc.1 _ (mem_union_right _ h),
    fun _ h _ k => pc.2 _ (mem_union_right _ h) _ (mem_union_right _ k)⟩
  obtain ⟨T,tr,tight,all⟩ := common_tight (L := fun v => available G Z n v c)
    legal inj (by
      rintro i hi ⟨f,h,g⟩
      apply bad i hi
      rw [← insert_union]
      exact fill_row paint h g)
  exact ⟨T,tr,fun v h => (mem_union.mp h).elim (tight v) (all v)⟩

/-- The joint bound applies even to a selection dropping some or
all incumbents. The matching is allowed to change on the entire row. -/
theorem joint_bound {S : Finset V} (tr : T ⊆ R)
    (block : ∀ v ∈ T ∪ I, L v ⊆ T.image c)
    (sub : S ⊆ R ∪ I) {f : V → ℕ} (inj : Set.InjOn f ↑S)
    (ok : ∀ v ∈ S, f v ∈ L v) : S.card ≤ R.card := by
  let A := S ∩ (T ∪ I)
  have le : A.card ≤ T.card := by
    have inc : A.image f ⊆ T.image c := by
      intro a h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact block v (mem_inter.mp hv).2 (ok v (mem_inter.mp hv).1)
    have j : Set.InjOn f ↑A := inj.mono (show (A : Set V) ⊆ S from inter_subset_left)
    exact (card_image_of_injOn j).symm.le.trans ((card_le_card inc).trans card_image_le)
  have rest : S \ (T ∪ I) ⊆ R \ T := by
    intro v h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨(mem_union.mp (sub a)).resolve_right
      (fun k => b (mem_union_right _ k)),fun k => b (mem_union_left _ k)⟩
  have := card_le_card rest
  have := card_sdiff_add_card_inter S (T ∪ I)
  have := card_sdiff_add_card_eq_card tr
  unfold A at le
  omega

/-- What could change if we recoloured the exterior? Unless the old
row itself has a Hall shortage, its size still bounds every selection. -/
theorem more_forces_shortage {S : Finset V} (pc : Paint G Z n c)
    (bad : ∀ i ∈ I, ¬ ColOn G (insert i (R ∪ Z)) n)
    (sub : S ⊆ R ∪ I) (big : R.card < S.card) (inj : Set.InjOn c ↑S)
    (ok : ∀ v ∈ S, c v ∈ available G Z n v c) :
    ∃ D ⊆ R, (D.biUnion (fun v => available G Z n v c)).card < D.card := by
  classical
  let L := fun v => available G Z n v c
  by_contra! hall
  obtain ⟨g,hg,distinct⟩ := Hyper.clique_sdr (K := R) (L := L) hall
  obtain ⟨T,tr,tight,all⟩ := common_tight (I := I) hg distinct (by
    rintro i hi ⟨f,a,b⟩
    apply bad i hi
    rw [← insert_union]
    exact fill_row pc a b)
  apply big.not_ge
  exact joint_bound (L := L) (c := g) tr
    (fun v h => (mem_union.mp h).elim (tight v) (all v)) sub inj ok

omit [DecidableEq V] in
/-- With one unit of slack, a Hall shortage pins the entire row. -/
theorem pinned (size : ∀ v ∈ R, R.card ≤ (L v).card + 1)
    (short : ∃ D ⊆ R, (D.biUnion L).card < D.card) :
    ∃ C : Finset ℕ, C.card + 1 = R.card ∧ ∀ v ∈ R, L v = C := by
  obtain ⟨D,dr,lt⟩ := short
  have le := card_le_card dr
  have cost (v) (h : v ∈ D) : L v ⊆ D.biUnion L :=
    fun _ k => mem_biUnion.mpr ⟨v,h,k⟩
  obtain ⟨i,h⟩ := card_pos.mp (show 0 < D.card by omega)
  have := card_le_card (cost i h)
  have := size i (dr h)
  have eq := eq_of_subset_of_card_le dr (by omega)
  refine ⟨_,show (D.biUnion L).card + 1 = R.card by omega,?_⟩
  intro v hv
  have := size v hv
  exact eq_of_subset_of_card_le (cost v (eq.symm ▸ hv)) (by omega)

#print axioms common_block
#print axioms more_forces_shortage
end ThreeEdges.Palette
