import ForcedCore
import OreContact

/-! # What a pair of low targets would leave on the exterior -/
namespace ThreeEdges.TwoExits
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {K F : SimpleGraph V} [DecidableRel K.Adj]
    {S B D U T : Finset V} {w u z v t : V}

structure Obstruction (F : SimpleGraph V) [DecidableRel F.Adj] (U : Finset V) (w : V) : Prop where
  crit : CriticalOn F U
  cap : ∀ a ∈ U, degIn F U a ≤ 5
  clusters : HighClusters F U
  sparse : SparseFours F U
  low : w ∈ lowPart F 4 U
  allLow : anchors F U w ⊆ lowPart F 4 U
  size : U.card ≠ 5

variable [DecidableRel F.Adj]
theorem Obstruction.nonOre (h : Obstruction F U w) : ¬ FiveOreOn F U := by
  intro o
  obtain ⟨a,hi,e⟩ := (ore_contact o h.cap).resolve_left (fun q => h.size q.1) w h.low
  have := (mem_filter.mp (h.allLow (mem_anchors.mpr ⟨hi.1,e⟩))).2
  have := hi.2
  omega

namespace Boundary
variable (h : Boundary K T S B w u z v t)
include h
theorem closed_four (d : FourForced K B D) (cl : CliqueOn K D)
    (nw : anchors K B w ⊆ D) : D = B := by
  apply Subset.antisymm d.sub
  by_contra no
  have rest := sdiff_nonempty.mpr no
  have dis := disjoint_insert_left.mpr ⟨h.wb,h.dis⟩
  have cov : T = (insert w S ∪ D) ∪ (B \ D) := by
    rw [union_assoc,union_sdiff_of_subset d.sub,h.all]
  have sep : Disjoint (insert w S ∪ D) (B \ D) :=
    disjoint_union_left.mpr ⟨dis.mono_right sdiff_subset,disjoint_sdiff⟩
  have small : cutEdges K (insert w S ∪ D) (B \ D) ⊆ cutEdges K S B := by
    rintro ⟨a,b⟩ e
    obtain ⟨ha,hb,ab⟩ := mem_cutEdges.mp e
    obtain ⟨bb,bd⟩ := mem_sdiff.mp hb
    rcases mem_union.mp ha with i | ad
    · rcases mem_insert.mp i with rfl | k
      · exact (bd (nw (mem_anchors.mpr ⟨bb,ab⟩))).elim
      exact mem_cutEdges.mpr ⟨k,bb,ab⟩
    have eq : anchors K D a = anchors K B a := by
      apply eq_of_subset_of_card_le (filter_subset_filter _ d.sub)
      change degIn K B a ≤ degIn K D a
      have k : degIn K D a + 1 = D.card := cl.degIn_add_one ad
      rw [d.size] at k
      have lim := d.small a ad
      omega
    exact (bd (mem_anchors.mp (eq.ge (mem_anchors.mpr ⟨bb,ab⟩))).1).elim
  have lo := h.crit.cut_lower cov sep ((insert_nonempty w S).mono subset_union_left) rest
  have hi := card_le_card small
  rw [card_cutEdges,card_cutEdges,h.cut] at hi
  omega

theorem reduce [Finite V] (low : ∀ y ∈ B, (∃ i ∈ insert w S, K.Adj i y) → degIn K T y = 4)
    (cl : HighClusters K T) (sp : SparseFours K T) :
    (B.card = 4 ∧ CliqueOn K B ∧ degIn K B w = 2) ∨
      ∃ (U : Finset V) (F : SimpleGraph V) (_ : DecidableRel F.Adj),
        U.card < T.card ∧ U ⊆ insert w B ∧ z ∈ U ∧ Obstruction F U w := by
  classical
  obtain ⟨D,d,zd,nw,_,miss⟩ := h.force_colours low
  have col : ColOn K B 4 := colOn_of_subgraph (h.crit.vertex w h.wt)
    (by rw [h.cov]; exact subset_union_right) (fun _ _ _ _ e => e)
  obtain ⟨U,F,c⟩ := d.extract h.wb col
  by_cases size : U.card = 5
  · have clique := c.crit.five_clique size
    have cd : CliqueOn K D := fun a ha b hb ne => c.edge (d.sub ha) (d.sub hb)
      (clique a (mem_filter.mp (c.low.2 ha)).1 b (mem_filter.mp (c.low.2 hb)).1 ne)
    have eq := h.closed_four d cd nw
    refine .inl ⟨eq ▸ d.size,eq ▸ cd,?_⟩
    rcases (rigid h.crit h.cov h.wt h.dis h.left h.right h.cut (h.cap _ h.wt)).2 with s | s
    · exact s.two
    exact (miss s.three (eq.ge (mem_cutEdges.mp h.vt).2.1)).elim
  obtain ⟨cap,hc,sparse⟩ := c.inherits h.sub h.cap cl sp
  have strict : U ⊂ T := by
    refine ⟨c.sub.trans (insert_subset h.wt h.sub),fun back => ?_⟩
    obtain ⟨a,as'⟩ := h.left
    have i := c.sub (back (h.all.ge (mem_union_left _ (mem_insert_of_mem as'))))
    exact disjoint_left.mp h.dis as' ((mem_insert.mp i).resolve_left (fun e => h.ws (e ▸ as')))
  exact .inr ⟨U,F,_,card_lt_card strict,c.sub,(mem_filter.mp (c.low.2 zd)).1,
    c.crit,cap,hc,sparse,c.low.1,c.apex.le.trans c.low.2,size⟩

end Boundary
#print axioms Boundary.reduce
#print axioms Obstruction.nonOre
end ThreeEdges.TwoExits
