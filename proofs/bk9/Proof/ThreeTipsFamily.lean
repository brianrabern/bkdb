import ThreeTipsLarge
import InactiveData

/-! A353 v2 VIII §5. The actual family of active completion groups. -/

namespace BK9.V3.Partition
open Finset Inactive Static

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

noncomputable def activeGroups (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (B W U : Finset V) : Finset (Finset V) :=
  (active J W U).image (highGroup G B)

def oppositeNode (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (B W U Q : Finset V) : Finset V :=
  (Q ∩ active J W U).biUnion (anchors G B)

noncomputable def countedContacts (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (v : V) : Finset V := anchors G B v ∩ (counted G B).biUnion id

/-- Inputs before invoking any joint-reference estimates. U indexes the
inactive highs in this particular witness and T gives their label mates. -/
structure WitnessGroups (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (p q : Position V) (D W U : Finset V) (T : V → Finset V) : Prop where
  min : Reverse.Minimum G
  tied : Tied G p q
  declared : Declared G q D
  witness : Witness G (q.H \ D) J W
  inactive : U ⊆ highs J W
  labelled : ∀ x ∈ U, x ∉ T x ∧ ∃ i z, q.right i = some (four T x,z)
  sole : ∀ x ∈ U, Sole G (anchors G q.B x) x

/-- The four separation and receipt estimates that use VIII §§1–4. -/
structure GroupBounds (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (p q : Position V) (D W U : Finset V) : Prop where
  separate : ∀ x ∈ active J W U, ∀ y ∈ active J W U, J.Adj x y →
    anchors G q.B x = anchors G q.B y
  large : ∀ x ∈ W, Large G x → (anchors G q.B x).card = 4 →
    (∀ y ∈ anchors G q.B x, Initiate G p D q x y (q.turn x y)) →
    ∀ y ∈ active J W U, J.Adj x y → anchors G q.B x = anchors G q.B y
  low_cap : ∀ v ∈ lowPart J 4 W, incoming J W (activeGroups G J q.B W U) U v ≤ 2
  tip_cap : ∀ x ∈ U, degIn J (active J W U) x ≤ 1

namespace WitnessGroups
variable (s : WitnessGroups G J p q D W U T)
include s

theorem full : Witness G q.H J W := s.witness.enlarge sdiff_subset

theorem stable : Stable G q := s.tied.stable s.min

theorem cap (x) (hx : x ∈ W) : degIn J W x ≤ 5 :=
  (card_le_card (s.full.anchors_le _)).trans
    (s.full.upper s.stable.primary.flip (s.min.degree_le _) hx)

theorem high (hx : x ∈ highs J W) : High G q.H x :=
  ⟨J,W,s.full,(mem_filter.mp hx).1,_,(mem_filter.mp hx).2.ge⟩

theorem star (hx : x ∈ active J W U) :
    highGroup G q.B x ⊆ W ∧ (highGroup G q.B x).card ≤ 4 ∧
    ∀ y ∈ highGroup G q.B x, x ≠ y → J.Adj x y := by
  obtain ⟨hw,hi⟩ := mem_filter.mp (mem_sdiff.mp hx).1
  exact s.full.completion_group s.min s.tied hw hi.ge

theorem overlap (hx : x ∈ active J W U) (hy : y ∈ highs J W)
    (ux : u ∈ highGroup G q.B x) (uy : u ∈ highGroup G q.B y) :
    anchors G q.B x = anchors G q.B y := by
  obtain ⟨hw,hi⟩ := mem_filter.mp (mem_sdiff.mp hx).1
  exact s.full.group_overlap s.min s.tied hw hi.ge (s.high hy) ux uy

theorem apart (hQ : Q ∈ activeGroups G J q.B W U) (hR : R ∈ activeGroups G J q.B W U)
    (diff : Q ≠ R) : Disjoint Q R := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hR
  exact disjoint_left.mpr fun _ ux uy => diff
    (congrArg (completions G) (s.overlap hx (mem_sdiff.mp hy).1 ux uy))

theorem own (hQ : Q ∈ activeGroups G J q.B W U) (xq : x ∈ Q) (hx : x ∈ active J W U) :
    Q = highGroup G q.B x := by
  by_contra diff
  exact disjoint_left.mp (s.apart hQ (mem_image_of_mem _ hx) diff) xq (mem_highGroup ..)

theorem group_eq (hx : x ∈ active J W U) :
    group (activeGroups G J q.B W U) x = highGroup G q.B x := by
  ext u
  rw [mem_group]
  constructor
  · rintro ⟨Q,hQ,xq,uq⟩
    exact s.own hQ xq hx ▸ uq
  exact fun k => ⟨_,mem_image_of_mem _ hx,mem_highGroup ..,k⟩

theorem node_eq (hx : x ∈ active J W U) :
    oppositeNode G J q.B W U (highGroup G q.B x) = anchors G q.B x := by
  ext u
  rw [oppositeNode,mem_biUnion]
  constructor
  · rintro ⟨y,hy,uy⟩
    obtain ⟨yx,ya⟩ := mem_inter.mp hy
    rw [s.overlap hx (mem_sdiff.mp ya).1 yx (mem_highGroup ..)]
    exact uy
  exact fun h => ⟨x,mem_inter.mpr ⟨mem_highGroup ..,hx⟩,h⟩

theorem node_apart (hQ : Q ∈ activeGroups G J q.B W U)
    (hR : R ∈ activeGroups G J q.B W U) (diff : Q ≠ R) :
    Disjoint (oppositeNode G J q.B W U Q) (oppositeNode G J q.B W U R) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hR
  rw [s.node_eq hx,s.node_eq hy]
  have hi := s.high (mem_sdiff.mp hx).1
  have hj := s.high (mem_sdiff.mp hy).1
  have h := s.stable.primary.flip
  apply disjoint_left.mpr
  intro u ux uy
  exact diff (congrArg (completions G) (h.opp_coincide s.min.degree_le hj.mem
    (hj.saves s.min h) (filter_subset ..) (hi.four s.min h) ux (mem_anchors.mp uy).2))

theorem excludes (hx : x ∈ active J W U) : Disjoint (highGroup G q.B x) U := by
  apply disjoint_left.mpr
  intro u ux hu
  have eq := s.overlap hx (s.inactive hu) ux (mem_highGroup ..)
  have hit := mem_completions.mp (mem_highGroup G q.B x)
  rw [eq] at hit
  exact (mem_sdiff.mp hx).2 ((s.sole u hu).2 x hit ▸ hu)

theorem eight_large (hR : R ∈ activeGroups G J q.B W U) (size : R.card = 4)
    (u) (hu : u ∈ R) : Large G u := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hR
  exact ((s.high (mem_sdiff.mp hx).1).four_group s.min s.tied size).2.1 u hu

theorem no_label (big : Large G x) : x ∉ labels U T := by
  intro hit
  obtain ⟨y,hy,xy⟩ := mem_biUnion.mp hit
  obtain ⟨_,i,z,lab⟩ := s.labelled y hy
  exact big.off s.min s.stable.right i _ z lab xy

end WitnessGroups
end BK9.V3.Partition
