import SinkFrozen

/-! # A common contact colour survives one arbitrary source of clashes -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}
namespace RowFrame
open Function
variable {a : ℕ} {S : Finset V}
local notation "U₀" => (attached G D Q)
local notation "E" => ((Y \ Q) \ attached G D Q)

def loadAt (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (c : V → ℕ) (x : V) (a : ℕ) := ((anchors G U x).filter fun v => c v = a).card

omit [DecidableEq V] in
/-- At a minimum, two clashes at one vertex use up its whole degree.
In that case its other three neighbours are all exterior and rainbow. -/
theorem load_bound (deg : degIn G H x + degIn G U x ≤ 5)
    (min : ∀ t ∈ range 4 \ (anchors G H x).image d, loadAt G U c x (d x) ≤ loadAt G U c x t) :
    loadAt G U c x (d x) ≤ if degIn G H x = 3 then 2 else 1 := by
  let A := range 4 \ (anchors G H x).image d
  have lo := le_card_sdiff ((anchors G H x).image d) (range 4)
  rw [card_range] at lo
  have high : ((anchors G H x).image d).card ≤ degIn G H x := card_image_le
  have l : A.card * loadAt G U c x (d x) ≤ degIn G U x := by
    calc
      _ = ∑ _v ∈ A, loadAt G U c x (d x) := by simp
      _ ≤ ∑ t ∈ A, loadAt G U c x t := sum_le_sum min
      _ ≤ _ := by
        unfold loadAt
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_filter_le ..
  by_cases low : degIn G H x ≤ 2
  · by_contra! no
    have bound : 2 ≤ loadAt G U c x (d x) := by split at no <;> omega
    have h := (Nat.mul_le_mul_left A.card bound).trans l
    unfold A at h
    omega
  have cap : loadAt G U c x (d x) ≤ degIn G U x := card_filter_le ..
  split <;> omega

private theorem least {T : Type} (cost : T → ℕ) (ok : T → Prop) (h : ∃ d, ok d) :
    ∃ f, ok f ∧ ∀ e, ok e → cost f ≤ cost e := by
  have start : ∃ n, ∃ f, ok f ∧ cost f = n := ⟨_,h.choose,h.choose_spec,rfl⟩
  obtain ⟨f,k,eq⟩ := Nat.find_spec start
  refine ⟨f,k,fun e j => ?_⟩
  rw [eq]
  exact Nat.find_min' start ⟨e,j,rfl⟩

variable (p : RowFrame G D Q Y) (old : FourOn G (attached G D Q) c)
    (mono : ∀ z ∈ Q.biUnion (anchors G D), c z = a)
    (sub : S ⊆ (Y \ Q) \ attached G D Q) (cap : ∀ x ∈ S, degIn G (Y \ Q) x ≤ 5)
include p old mono sub cap

/-- The set S covers every exterior endpoint of a clash. All colours
off S may differ from those at the original position. -/
theorem charge (paint : FourOn G (Y \ Q) d)
    (cover : ∀ v ∈ U₀, ∀ y ∈ E, G.Adj v y → c v = d y → y ∈ S)
    (changed : ∃ z ∈ Q.biUnion (anchors G D), d z ≠ a) :
    4 ≤ ∑ x ∈ S, if degIn G E x = 3 then 2 else (1 : ℕ) := by
  let cost := fun f : V → ℕ => ∑ x ∈ S, loadAt G U₀ c x (f x)
  let ok := fun f => FourOn G (Y \ Q) f ∧
    (∀ v ∈ U₀, ∀ y ∈ E, G.Adj v y → c v = f y → y ∈ S) ∧
    ∃ z ∈ Q.biUnion (anchors G D), f z ≠ a
  obtain ⟨f,⟨col,hit,z,k,n⟩,min⟩ := least cost ok ⟨d,paint,cover,changed⟩
  have four : 4 ≤ cost f := by
    refine Nat.le_trans (four_conflicts old p col mono k n) ?_
    let F := fun x => (anchors G U₀ x).filter fun v => c v = f x
    have inc : conflicts G U₀ E c f ⊆ S.biUnion F := by
      intro v l
      obtain ⟨i,y,j,e,r⟩ := mem_filter.mp l
      exact mem_biUnion.mpr ⟨y,hit v i y j e r,mem_filter.mpr ⟨mem_anchors.mpr ⟨i,e.symm⟩,r⟩⟩
    exact (card_le_card inc).trans card_biUnion_le
  apply four.trans
  apply sum_le_sum
  intro x i
  have u : U₀ ⊆ Y \ Q := (filter_subset ..).trans p.sub
  have deg := cap _ i
  rw [← union_sdiff_of_subset u,degIn_union disjoint_sdiff,add_comm] at deg
  apply load_bound (c := c) (d := f) deg
  intro t j
  obtain ⟨t4,miss⟩ := mem_sdiff.mp j
  have sm : FourOn G E f := ⟨fun _ l => col.bound _ (mem_sdiff.mp l).1,
    fun _ l _ r => col.valid _ (mem_sdiff.mp l).1 _ (mem_sdiff.mp r).1⟩
  obtain ⟨e,q,keep⟩ := p.extend (ThreeEdges.Boundary.repaint (x := x) sm (mem_range.mp t4)
    (fun y l h r => miss (mem_image.mpr ⟨y,mem_anchors.mpr ⟨l,h⟩,r⟩)))
  have off (y) (l : y ∈ E) (r : y ≠ x) : e y = f y := (keep _ l).trans (update_of_ne r _ _)
  have best := min e ⟨q,by
    intro v l y r h m
    by_cases a : y = x
    · exact a.symm ▸ i
    exact hit _ l _ r h (m.trans (off y r a)),by
    by_contra! same
    exact n ((p.unchanged q same (sub i) (cap _ i) col
      (fun _ l h => (off _ l h).symm) k).trans (same z k))⟩
  have same : (∑ y ∈ S.erase x, loadAt G U₀ c y (e y)) =
      ∑ y ∈ S.erase x, loadAt G U₀ c y (f y) :=
    sum_congr rfl fun _ l => by rw [off _ (sub (mem_erase.mp l).2) (mem_erase.mp l).1]
  unfold cost at best
  rw [← sum_erase_add _ _ i,← sum_erase_add _ (fun y => loadAt G U₀ c y (e y)) i,
    same,keep _ (sub i),update_self] at best
  exact Nat.le_of_add_le_add_left best

theorem transport (small : (∑ x ∈ S, if degIn G E x = 3 then 2 else (1 : ℕ)) < 4)
    (ext : FourOn G E d) (cover : ∀ v ∈ U₀, ∀ y ∈ E, G.Adj v y → c v = d y → y ∈ S) :
    ∃ e, FourOn G (Y \ Q) e ∧ (∀ y ∈ E, e y = d y) ∧
      ∀ z ∈ Q.biUnion (anchors G D), e z = a := by
  obtain ⟨e,col,keep⟩ := p.extend ext
  refine ⟨e,col,keep,fun z k => by_contra fun n => small.not_ge ?_⟩
  exact p.charge old mono sub cap col
    (fun v l y j h t => cover v l y j h (t.trans (keep y j))) ⟨z,k,n⟩

#print axioms transport
end RowFrame
end ThreeEdges.Support.Policy
