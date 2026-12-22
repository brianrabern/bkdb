import HistoriesColours
import Partition.Wide

/-! A353 v2 VII §4. Supplies at a declaration. The attached rows are defined
on the original side. Their only possible conflict would already make a
counted component there. -/

namespace BK9.V3.Histories
open Finset BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q r s p : Position V} {W U : Step V} {l k : Trace V}
  {x a u v z b : V} {D E R O P Q : Finset V}

theorem wide (m : Reverse.Minimum G) (p : Position V) : Wider G (Wide G p) :=
  fun _ _ _ _ h => ⟨(h.source.stable m).primary.flip,h.effect m,h.left,h.right,
    h.book_left,h.book_right⟩

theorem Walk.tied (h : Walk (Wide G p) q l r) (m : Reverse.Minimum G) (t : Tied G p q) :
    Tied G p r := by
  induction h with
  | nil => exact t
  | cons a _ ih => exact ih (a.target m)

def Attached (G : SimpleGraph V) [DecidableRel G.Adj] (B R : Finset V) (u : V) :=
  u ∈ R ∧ 0 < degIn G (B \ R) u

/-- The extra ordinary-node data are used only when v sees every option.
For two T occupants v sees exactly one, so that branch is unnecessary. -/
structure OrdinaryData (G : SimpleGraph V) [DecidableRel G.Adj] (q : Position V)
    (D : Finset V) (v : V) (R : Finset V) : Prop where
  label : ∃ i w, q.left i = some (R,w)
  uncounted : ∀ C ∈ counted G q.B, ¬ R ⊆ C
  miss : ∀ u, Attached G q.B R u → ¬ G.Adj v u ∧ ∀ d ∈ D, ¬ G.Adj u d

structure Node (G : SimpleGraph V) [DecidableRel G.Adj] (W : Step V)
    (q : Position V) (D : Finset V) (v : V) (R O : Finset V) : Prop where
  sub : R ⊆ q.B
  four : G.IsNClique 4 R
  use : ∀ u ∈ R, ReachUse G W q u
  options : O ⊆ R
  two : 2 ≤ O.card
  move : ∀ u ∈ O, CanMove W q u
  miss : ∀ u ∈ O, ∀ d ∈ D, ¬ G.Adj u d
  hit : ∃ u ∈ O, G.Adj v u
  full : (∀ u ∈ O, G.Adj v u) → OrdinaryData G q D v R

def Pick (G : SimpleGraph V) [DecidableRel G.Adj] (q : Position V) (v : V)
    (R O : Finset V) (z : V) : Prop :=
  (z ∈ O ∧ ¬ G.Adj v z) ∨ ((∀ u ∈ O, G.Adj v u) ∧ Attached G q.B R z)

namespace Node
variable (n : Node G W q D v R O) (m : Reverse.Minimum G) (w : Wider G W)
include n

omit [Fintype V] in
theorem pick_mem (h : Pick G q v R O z) : z ∈ R :=
  h.elim (fun h => n.options h.1) (fun h => h.2.1)

theorem tree (good : Good G q) (all : ∀ u ∈ O, G.Adj v u) : Tree G R := by
  obtain ⟨i,z,lab⟩ := (n.full all).label
  exact .node n.four ⟨_,n.four.insert (good.left.label _ _ _ lab).record,subset_insert _ _⟩

theorem pick (good : Good G q) : ∃ z, Pick G q v R O z := by
  by_cases all : ∀ u ∈ O, G.Adj v u
  case neg =>
    push Not at all
    obtain ⟨u,hu,e⟩ := all
    exact ⟨u,.inl ⟨hu,e⟩⟩
  by_contra no
  apply (n.full all).uncounted R _ (Subset.refl _)
  refine mem_counted.mpr ⟨n.sub,n.tree good all,?_⟩
  intro u hu y hy e
  by_contra out
  exact no ⟨u,.inr ⟨all,hu,card_pos.mpr ⟨y,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hy,out⟩,e⟩⟩⟩⟩

include m w

theorem exits (hu : u ∈ R) : degIn G (q.B \ R) u ≤ 1 := by
  have cap := (n.use u hu).cap m w (n.sub hu)
  rw [four_degree n.sub n.four hu] at cap
  omega

theorem pick_exit (pick : Pick G q v R O z) (ha : a ∈ q.B) (out : a ∉ R)
    (adj : G.Adj z a) :
    (∀ u ∈ O, G.Adj v u) ∧ ∀ y ∈ q.B, y ∉ R → G.Adj z y → y = a := by
  have mem : a ∈ anchors G (q.B \ R) z := mem_anchors.mpr ⟨mem_sdiff.mpr ⟨ha,out⟩,adj⟩
  refine ⟨?_,fun y hy ny e => card_le_one_iff.mp (n.exits m w (n.pick_mem pick))
    (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hy,ny⟩,e⟩) mem⟩
  rcases pick with h|h
  · obtain ⟨l,r,path,hit⟩ := n.move z h.1
    have deg := path.touched w m (n.sub (n.options h.1)) hit
    rw [four_degree n.sub n.four (n.options h.1)] at deg
    have pos : 0 < degIn G (q.B \ R) z := card_pos.mpr ⟨_,mem⟩
    omega
  exact h.1

/-- If every pair conflicts, every exterior incidence has the same ends. -/
theorem all_exit (other : Node G W q D v P Q) (sep : Disjoint R P)
    (hz : Pick G q v R O z) (hb : Pick G q v P Q b)
    (all : ∀ x, Pick G q v R O x → ∀ y, Pick G q v P Q y → G.Adj x y) :
    (∀ u ∈ O, G.Adj v u) ∧
    ∀ x ∈ R, ∀ y ∈ q.B, y ∉ R → G.Adj x y → x = z ∧ y = b := by
  have zr := n.pick_mem hz
  have bp := other.pick_mem hb
  obtain ⟨full,one⟩ := n.pick_exit m w hz (other.sub bp)
    (disjoint_right.mp sep bp) (all _ hz _ hb)
  have unique := (other.pick_exit m w hb (n.sub zr)
    (disjoint_left.mp sep zr) (all _ hz _ hb).symm).2
  refine ⟨full,?_⟩
  intro x hx y hy out adj
  have pick : Pick G q v R O x := .inr
    ⟨full,hx,card_pos.mpr ⟨y,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hy,out⟩,adj⟩⟩⟩
  have eq := unique _ (n.sub hx) (disjoint_left.mp sep hx) (all _ pick _ hb).symm
  exact ⟨eq,one _ hy out (eq ▸ adj)⟩

theorem compatible (good : Good G q) (other : Node G W q D v P Q) (sep : Disjoint R P) :
    ∃ z b, Pick G q v R O z ∧ Pick G q v P Q b ∧ ¬ G.Adj z b := by
  by_contra! all
  obtain ⟨z,hz⟩ := n.pick good
  obtain ⟨b,hb⟩ := other.pick good
  obtain ⟨full,left⟩ := n.all_exit m w other sep hz hb (fun x hx y hy => all x y hx hy)
  obtain ⟨full',right⟩ := other.all_exit m w n sep.symm hb hz (fun y hy x hx => (all x y hx hy).symm)
  have bridge : Bridge G R P z b := ⟨sep,n.pick_mem hz,other.pick_mem hb,all z b hz hb,
    fun x hx y hy adj => left _ hx _ (other.sub hy) (disjoint_right.mp sep hy) adj⟩
  apply (n.full full).uncounted (R ∪ P) _ subset_union_left
  refine mem_counted.mpr ⟨union_subset n.sub other.sub,
    (n.tree good full).join (other.tree good full') bridge,?_⟩
  intro x hx y hy e
  rw [mem_union]
  rcases mem_union.mp hx with h|h
  · by_cases yr : y ∈ R
    · exact .inl yr
    exact .inr ((left x h y hy yr e).2.symm ▸ bridge.right)
  by_cases yp : y ∈ P
  · exact .inr yp
  exact .inl ((right x h y hy yp e).2.symm ▸ bridge.left)

end Node
end BK9.V3.Histories
