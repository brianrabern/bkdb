import SinkFourConflicts

/-! # Exterior vertices with a nonzero boundary weight are frozen -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}
namespace RowFrame
open ThreeEdges.Boundary Function
variable {a : ℕ} (p : RowFrame G D Q Y) (col : FourOn G (Y \ Q) c)
    (mono : ∀ z ∈ Q.biUnion (anchors G D), c z = a)
local notation "E" => ((Y \ Q) \ attached G D Q)

include col in
private theorem zero_of_same {w : V → ℤ} {k : ℤ}
    (eq : ∀ d, FourOn G (Y \ Q) d → ∀ a : ℕ, a < 4 →
      (if d z = a then k else 0) + (∑ v ∈ E, if d v = a then w v else 0) =
        (if c z = a then k else 0) + ∑ v ∈ E, if c v = a then w v else 0)
    (i : x ∈ E) (paint : FourOn G (Y \ Q) d) (n : d x ≠ c x)
    (off : ∀ v ∈ E, v ≠ x → d v = c v) (same : d z = c z) : w x = 0 := by
  have h := eq _ paint _ (col.bound _ (mem_sdiff.mp i).1)
  rw [same,add_right_inj,← sum_erase_add _ _ i,← sum_erase_add _ (fun v =>
    if c v = c x then w v else 0) i] at h
  have s : (∑ v ∈ (E).erase x, if d v = c x then w v else 0) =
      ∑ v ∈ (E).erase x, if c v = c x then w v else 0 :=
    sum_congr rfl fun v j => by rw [off _ (mem_erase.mp j).2 (mem_erase.mp j).1]
  simpa [s,n] using h.symm

include p col mono in
/-- A single change downstairs cannot move even one of the eight
colours upstairs. Otherwise four of five neighbours show one colour,
so a different change works upstairs without moving any contact. -/
theorem unchanged (i : x ∈ E) (cap : degIn G (Y \ Q) x ≤ 5)
    (paint : FourOn G (Y \ Q) d) (off : ∀ v ∈ E, v ≠ x → d v = c v)
    (k : z ∈ Q.biUnion (anchors G D)) : d z = c z := by
  by_contra no
  have inc : attached G D Q ⊆ Y \ Q := (filter_subset ..).trans p.sub
  let B := conflicts G (attached G D Q) E c d
  have old : FourOn G (attached G D Q) c :=
    ⟨fun _ j => col.bound _ (inc j),fun _ j _ l => col.valid _ (inc j) _ (inc l)⟩
  have big : 4 ≤ B.card := p.four_conflicts old paint mono k (by rwa [← mono _ k])
  have hit (v) (h : v ∈ B) : G.Adj x v ∧ c v = d x := by
    obtain ⟨l,y,j,e,r⟩ := mem_filter.mp h
    by_cases g : y = x
    · subst y; exact ⟨e.symm,r⟩
    exact (col.valid _ (inc l) _ (mem_sdiff.mp j).1 e (r.trans (off _ j g))).elim
  let N := anchors G (Y \ Q) x
  have sub : B ⊆ N := fun _ h => mem_anchors.mpr ⟨inc (mem_filter.mp h).1,(hit _ h).1⟩
  have bound : N.card ≤ 5 := cap
  have small : (N \ B).card ≤ 1 := by have := card_sdiff_add_card_eq_card sub; omega
  let A := insert (c x) (insert (d x) ((N \ B).image c))
  have few : A.card < (range 4).card := by
    have u := card_insert_le (c x) (insert (d x) ((N \ B).image c))
    have l := card_insert_le (d x) ((N \ B).image c)
    have e := card_image_le (f := c) (s := N \ B)
    rw [card_range]
    unfold A
    omega
  obtain ⟨t,t4,miss⟩ := exists_mem_notMem_of_card_lt_card few
  have ok := repaint (x := x) col (mem_range.mp t4) (by
    intro v l e r
    apply miss
    apply mem_insert_of_mem
    by_cases h : v ∈ B
    · exact mem_insert.mpr (.inl (r.symm.trans (hit _ h).2))
    exact mem_insert_of_mem (mem_image.mpr ⟨v,mem_sdiff.mpr ⟨mem_anchors.mpr ⟨l,e⟩,h⟩,r⟩))
  obtain ⟨w,m,f⟩ := contact_formula k
  have zx : z ≠ x := fun e => (mem_sdiff.mp i).2 (e ▸ in_attached k)
  have zero := zero_of_same col (w := w) (k := 1) (z := z)
    (fun _ u _ h => (f Y p _ u _ h).trans (f Y p c col _ h).symm)
    i ok (by rw [update_self]; exact fun e => miss (mem_insert.mpr (.inl e)))
    (fun _ _ n => update_of_ne n _ _) (update_of_ne zx _ _)
  have e := (f Y p d paint _ (col.bound _ (inc (in_attached k)))).trans
    (f Y p c col _ (col.bound _ (inc (in_attached k)))).symm
  have s : (∑ v ∈ E, if d v = c z then w v else 0) =
      ∑ v ∈ E, if c v = c z then w v else 0 := by
    apply sum_congr rfl
    intro v j
    by_cases n : v = x
    · simp [n,zero]
    rw [off v j n]
  simp [s,no] at e

include p col mono in
/-- In particular every single edge into one of the eight components
forces all three other colours on neighbours in the smaller exterior. -/
theorem frozen (i : x ∈ E) (cap : degIn G (Y \ Q) x ≤ 5)
    (g : Component G D C) (zc : z ∈ C) (k : z ∈ Q.biUnion (anchors G D))
    (live : Responsive G C x) :
    (range 4).erase (c x) ⊆ (anchors G E x).image c := by
  intro t h
  obtain ⟨n,u⟩ := mem_erase.mp h
  by_contra miss
  have small : FourOn G E c :=
    ⟨fun _ j => col.bound _ (mem_sdiff.mp j).1,
      fun _ j _ l => col.valid _ (mem_sdiff.mp j).1 _ (mem_sdiff.mp l).1⟩
  obtain ⟨d,paint,keep⟩ := p.extend (repaint (x := x) small (mem_range.mp u)
    (fun v j e r => miss (mem_image.mpr ⟨v,mem_anchors.mpr ⟨j,e⟩,r⟩)))
  have off (v) (j : v ∈ E) (l : v ≠ x) : d v = c v := (keep v j).trans (update_of_ne l _ _)
  have same := p.unchanged col mono i cap paint off k
  obtain ⟨w,b,nz⟩ := live
  obtain ⟨y,l,j⟩ := mem_biUnion.mp k
  exact nz (zero_of_same col (w := weight G C w) (k := w z)
    (fun _ f _ r => (p.equation g zc l j b f _ r).trans (p.equation g zc l j b col _ r).symm)
    i paint (by rw [keep _ i,update_self]; exact n) off same)

include p col mono in
theorem single_edge (i : x ∈ E) (cap : degIn G (Y \ Q) x ≤ 5)
    (g : Component G D C) (zc : z ∈ C) (k : z ∈ Q.biUnion (anchors G D))
    (one : degIn G C x = 1) : 3 ≤ degIn G E x := by
  obtain ⟨v,h⟩ := card_eq_one.mp (show (anchors G C x).card = 1 from one)
  have vc := (mem_anchors.mp (show v ∈ anchors G C x by simp [h])).1
  obtain ⟨w,b,r,_⟩ := rooted g.conn g.nonempty v vc
  have live : Responsive G C x := ⟨w,b,by rw [one_weight h,r]; decide⟩
  have le := card_le_card (p.frozen col mono i cap g zc k live)
  rw [card_erase_of_mem (mem_range.mpr (col.bound _ (mem_sdiff.mp i).1)),card_range] at le
  exact le.trans card_image_le

#print axioms frozen
end RowFrame
end ThreeEdges.Support.Policy
