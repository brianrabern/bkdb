import SplitLows

/-! # Adjacent highs have at most one common neighbour -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [dec : DecidableRel G.Adj]
    {S T : Finset V} {x y u v a b : V}

def SingleCommon (G : SimpleGraph V) (S : Finset V) (a b : V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj a u → G.Adj b u → G.Adj a v → G.Adj b v → u = v

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem SingleCommon.swap (h : SingleCommon G S a b) : SingleCommon G S b a :=
  fun u hu v hv bu au bv av => h u hu v hv au bu av bv

namespace LowTriangle
variable (d : LowTriangle G S T x y) (h : CriticalOn G S) (cap : ∀ a ∈ S, degIn G S a ≤ 5)
include d h

theorem projected_contact (ar : a ∈ rest S T x y) (hu : u ∈ S) (e : G.Adj a u) :
    (reduced G S T x y).Adj a (foldTo (rest S T x y) x u) := by
  have j := d.reverse_join h
  by_cases m : u ∈ rest S T x y
  · rw [foldTo.inside m]
    exact (j.interior _ ar _ m).mpr e
  · rw [foldTo.outside m]
    apply Adj.symm
    apply (j.split _ ar).mpr
    rw [j.support,mem_union] at hu
    rcases j.boundary _ (hu.resolve_right m) _ ar e.symm with rfl | rfl
    · exact .inl e.symm
    · exact .inr e.symm

theorem contacts_injective (ar : a ∈ rest S T x y)
    (hu : u ∈ S) (hv : v ∈ S) (e : G.Adj a u) (f : G.Adj a v)
    (eq : foldTo (rest S T x y) x u = foldTo (rest S T x y) x v) : u = v := by
  have j := d.reverse_join h
  by_cases ur : u ∈ rest S T x y
  · rw [foldTo.inside ur] at eq
    exact (foldGraph.preimage j.x_out ur eq.symm).symm
  by_cases vr : v ∈ rest S T x y
  · rw [foldTo.inside vr] at eq
    exact foldGraph.preimage j.x_out vr eq
  rw [j.support, mem_union] at hu hv
  rcases j.boundary _ (hu.resolve_right ur) _ ar e.symm with rfl | rfl <;>
    rcases j.boundary _ (hv.resolve_right vr) _ ar f.symm with rfl | rfl
  · rfl
  · exact (j.separate _ ar e.symm f.symm).elim
  · exact (j.separate _ ar f.symm e.symm).elim
  · rfl

theorem old_pair (ar : a ∈ rest S T x y) (br : b ∈ rest S T x y)
    (child : SingleCommon (reduced G S T x y) (insert x (rest S T x y)) a b) :
    SingleCommon G S a b := by
  intro u hu v hv au bu av bv
  exact d.contacts_injective h ar hu hv au av
    (child _ (foldTo.mem ..) _ (foldTo.mem ..) (d.projected_contact h ar hu au)
      (d.projected_contact h br hu bu) (d.projected_contact h ar hv av)
      (d.projected_contact h br hv bv))

include cap in
theorem new_pair (hb : HighAt G S b) (xb : G.Adj x b) : SingleCommon G S x b := by
  classical
  have br : b ∈ rest S T x y := by
    rcases d.high_cases hb with rfl | rfl | br
    · exact (xb.ne rfl).elim
    · exact (d.missing xb).elim
    · exact br
  have inside (w) (hw : w ∈ S) (xw : G.Adj x w) (bw : G.Adj b w) :
      w ∈ rest S T x y := by
    refine mem_sdiff.mpr ⟨hw,?_⟩
    simp only [mem_insert]
    rintro (rfl | rfl | wt)
    · exact xw.ne rfl
    · exact d.missing xw
    · exact d.no_cross wt br bw.symm
  intro u hu v hv xu bu xv bv
  by_contra ne
  have inc : ({b,u,v} : Finset V) ⊆ anchors G (rest S T x y) x := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_anchors.mpr ⟨br,xb⟩
    · exact mem_anchors.mpr ⟨inside _ hu xu bu,xu⟩
    · exact mem_anchors.mpr ⟨inside _ hv xv bv,xv⟩
  have count : ({b,u,v} : Finset V).card = 3 := card_eq_three.mpr ⟨b,u,v,bu.ne,bv.ne,ne,rfl⟩
  have bound := (card_le_card inc).trans
    (d.degrees h (cap _ d.hx) (cap _ d.hy)).2.2.1.le
  omega

end LowTriangle

theorem LowSplitOn.adjacent_highs (l : LowSplitOn G S) :
    ∀ a b, HighAt G S a → HighAt G S b → G.Adj a b → SingleCommon G S a b := by
  classical
  revert dec
  induction l with
  | five size cl =>
    intro _ _ _ ha _ _
    have := cl.degIn_add_one ha.1
    have := ha.2
    omega
  | @split G S T x y inst d h cap _ ih =>
    intro de a b ha hb ab
    have same : de = inst := Subsingleton.elim _ _
    subst de
    rcases d.high_cases ha with rfl | rfl | ar
    · exact d.new_pair h cap hb ab
    · exact d.swap.new_pair h cap hb ab
    rcases d.high_cases hb with rfl | rfl | br
    · exact (d.new_pair h cap ha ab.symm).swap
    · exact (d.swap.new_pair h cap ha ab.symm).swap
    exact d.old_pair h ar br
      (ih a b ((d.reduced_high h cap).mpr ⟨ar,ha⟩) ((d.reduced_high h cap).mpr ⟨br,hb⟩)
        (((d.reverse_join h).interior _ ar _ br).mpr ab))

/-- The two high rows of an eight with an omitted mate edge would violate
this conclusion. The edge status between u and v is immaterial. -/
theorem LowSplitOn.no_double_contact (l : LowSplitOn G S) (ha : HighAt G S a)
    (hb : HighAt G S b) (ab : G.Adj a b) (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v)
    (au : G.Adj a u) (bu : G.Adj b u) (av : G.Adj a v) (bv : G.Adj b v) : False :=
  ne (l.adjacent_highs a b ha hb ab u hu v hv au bu av bv)

end BK9.V3
