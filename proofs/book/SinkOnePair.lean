import SinkKeepRow

/-! # Keep the two components of just one seat -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}
variable {A B S T R : Finset V} {a : ℕ} {i j u : V}

noncomputable def wing (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (x : V) :=
  attached G D {x}

theorem mem_wing : v ∈ wing G D x ↔ v ∈ D ∧ ∃ z ∈ anchors G D x, Reach G D z v := by
  simp only [wing,attached,singleton_biUnion,mem_filter]

theorem wing_sub (l : x ∈ Q) : wing G D x ⊆ attached G D Q := by
  intro v h
  obtain ⟨k,z,m,r⟩ := mem_wing.mp h
  exact mem_filter.mpr ⟨k,z,mem_biUnion.mpr ⟨x,l,m⟩,r⟩

namespace RowFrame
variable (p : RowFrame G D Q Y)
local notation "E" => ((Y \ Q) \ attached G D Q)
include p

theorem disjoint_wings : (Q : Set V).PairwiseDisjoint (wing G D) := by
  intro i k j l n
  apply Finset.disjoint_left.mpr
  intro v g h
  obtain ⟨_,z,r,b⟩ := mem_wing.mp g
  obtain ⟨_,w,t,e⟩ := mem_wing.mp h
  have eq := p.sep z (mem_biUnion.mpr ⟨i,k,r⟩) w (mem_biUnion.mpr ⟨j,l,t⟩)
    (b.trans (Reach.symm e (mem_anchors.mp t).1))
  exact Finset.disjoint_left.mp (p.dis k l n) r (eq ▸ t)

/-- The other three pairs and their components may be forgotten.
Only compatibility with one pair of components matters. -/
theorem one_pair (old : FourOn G (attached G D Q) c)
    (k : i ∈ Q) (mono : ∀ z ∈ anchors G D i, c z = a)
    (ext : FourOn G E d)
    (ok : ∀ v ∈ wing G D i, ∀ y ∈ E, G.Adj v y → c v ≠ d y) :
    ∃ e, FourOn G (Y \ Q) e ∧ ∀ z ∈ Q.biUnion (anchors G D), e z = a := by
  obtain ⟨e,h,t⟩ := p.extend ext
  refine ⟨e,h,fun z l => ?_⟩
  obtain ⟨j,u,w⟩ := mem_biUnion.mp l
  obtain ⟨v,r,m⟩ := mem_image.mp ((p.pal e h j u i k).le (mem_image_of_mem e w))
  rw [← m,← mono _ r]
  by_contra ne
  obtain ⟨x,g,path⟩ := p.clash old h k r ne
  obtain ⟨f,y,o,b,s⟩ := mem_filter.mp g
  exact ok x (mem_wing.mpr ⟨(mem_filter.mp f).1,v,r,path⟩) y o b (s.trans (t _ o))

end RowFrame

/-- The obstruction left by prescribing c on B. B need not itself be
contained in the exterior. -/
def fitsWing (G : SimpleGraph V) (B T : Finset V) (c : V → ℕ) :=
  ∃ d, FourOn G T d ∧ ∀ v ∈ B, ∀ y ∈ T, G.Adj v y → c v ≠ d y

def toll (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (c : V → ℕ) (x : V) :=
  ((anchors G B x).image c).card

theorem wing_minimal (bad : ¬ fitsWing G B H c) :
    ∃ T ⊆ H, ¬ fitsWing G B T c ∧
      (∀ A ⊂ T, fitsWing G B A c) ∧
      ∀ x ∈ T, 4 ≤ degIn G T x + toll G B c x := by
  let L := H.powerset.filter fun A => ¬ fitsWing G B A c
  obtain ⟨T,k,least⟩ := exists_min_image L card
    ⟨H,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩⟩
  obtain ⟨l,no⟩ := mem_filter.mp k
  have th := mem_powerset.mp l
  have small (A) (h : A ⊂ T) : fitsWing G B A c := by
    by_contra n
    exact (card_lt_card h).not_ge (least A
      (mem_filter.mpr ⟨mem_powerset.mpr (h.1.trans th),n⟩))
  refine ⟨T,th,no,small,fun x i => ?_⟩
  obtain ⟨d,paint,good⟩ := small _ (erase_ssubset i)
  by_contra! lt
  have size : ((anchors G T x).image d ∪ (anchors G B x).image c).card < (range 4).card :=
    lt_of_le_of_lt ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _))
      (by rw [card_range]; exact lt)
  obtain ⟨a,h,n⟩ := exists_mem_notMem_of_card_lt_card size
  have e := Paint.extend paint (notMem_erase x T) (mem_range.mp h) (fun v j adj r =>
    n (mem_union_left _ (mem_image.mpr ⟨v,mem_anchors.mpr ⟨mem_of_mem_erase j,adj⟩,r⟩)))
  rw [insert_erase i] at e
  apply no
  refine ⟨_,e,fun v j y t edge => ?_⟩
  by_cases m : y = x
  · subst y
    simpa using (show c v ≠ a from fun r =>
      n (mem_union_right _ (mem_image.mpr ⟨v,mem_anchors.mpr ⟨j,edge.symm⟩,r⟩)))
  simpa [m] using good v j y (mem_erase.mpr ⟨m,t⟩) edge

end ThreeEdges.Support.Policy
