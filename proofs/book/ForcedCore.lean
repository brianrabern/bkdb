import FixedBoundary
import HighClusters
import DensityTriangle

/-! # A critical graph obtained from four forced colours

Keep just the exterior B and use the old label w for a new vertex
adjacent to the four terminals. Every high of a critical subgraph
keeps its entire neighbourhood.
-/
namespace ThreeEdges.TwoExits
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {K F : SimpleGraph V} [DecidableRel K.Adj]
    {S B D U T : Finset V} {w u z v t : V}

def SparseFours (K : SimpleGraph V) [DecidableRel K.Adj] (T : Finset V) :=
  ∀ Q : Finset V, Q.card = 4 → CliqueOn K Q → (∀ a ∈ Q, HighAt K T a) →
    ∀ y ∈ T, y ∉ Q → degIn K Q y ≤ 1

def cone (K : SimpleGraph V) (B D : Finset V) (w : V) : SimpleGraph V where
  Adj a b := (a ∈ B ∧ b ∈ B ∧ K.Adj a b) ∨ (a = w ∧ b ∈ D ∧ b ≠ w) ∨
    (b = w ∧ a ∈ D ∧ a ≠ w)
  symm := by
    constructor
    rintro a b (⟨ha,hb,e⟩ | e | e)
    · exact .inl ⟨hb,ha,e.symm⟩
    · exact .inr (.inr e)
    exact .inr (.inl e)
  loopless := by
    constructor
    intro a
    simp
    exact fun h _ => h

structure Core (K F : SimpleGraph V) [DecidableRel K.Adj] (B D U : Finset V) (w : V) : Prop where
  sub : U ⊆ insert w B
  le : F ≤ cone K B D w
  crit : CriticalOn F U
  out : w ∉ B
  forces : FourForced K B D
  mem : w ∈ U

theorem FourForced.extract [Finite V] (d : FourForced K B D) (out : w ∉ B)
    (col : ColOn K B 4) : ∃ U F, Core K F B D U w := by
  have bad : ¬ ColOn (cone K B D w) (insert w B) 4 := by
    rintro ⟨c,b,p⟩
    have hc : FourOn K B c := ⟨fun _ h => b _ (mem_insert_of_mem h),
      fun _ h _ i e => p _ (mem_insert_of_mem h) _ (mem_insert_of_mem i) (.inl ⟨h,i,e⟩)⟩
    obtain ⟨a,ha,eq⟩ := mem_image.mp (d.full c hc (mem_range.mpr (b w (mem_insert_self ..))))
    exact p a (mem_insert_of_mem (d.sub ha)) w (mem_insert_self ..)
      (.inr (.inr ⟨rfl,ha,fun e => out (e ▸ d.sub ha)⟩)) eq
  obtain ⟨U,sub,F,le,crit,_⟩ := exists_criticalOn bad
  refine ⟨U,F,sub,le,crit,out,d,?_⟩
  by_contra no
  have ne (a) (ha : a ∈ U) : a ≠ w := fun e => no (e ▸ ha)
  apply crit.bad
  refine colOn_of_subgraph col (fun a ha => (mem_insert.mp (sub ha)).resolve_left (ne _ ha)) ?_
  intro a ha b hb e
  exact ((le e).resolve_right fun k => k.elim (fun r => ne _ ha r.1) (fun r => ne _ hb r.1)).2.2

namespace Core
variable [DecidableRel F.Adj] (c : Core K F B D U w)
include c
theorem apex : anchors F U w = D := by
  apply eq_of_subset_of_card_le _ (c.forces.size.le.trans (c.crit.min_degree c.mem))
  intro a ha
  rcases c.le (mem_anchors.mp ha).2 with h | h | h
  · exact (c.out h.1).elim
  · exact h.2.1
  exact (h.2.2 rfl).elim

omit [DecidableRel F.Adj] in
theorem edge {a b} (ab : a ∈ B) (bb : b ∈ B) (e : F.Adj a b) : K.Adj a b := by
  rcases c.le e with h | h | h
  · exact h.2.2
  · exact (c.out (h.1 ▸ ab)).elim
  exact (c.out (h.1 ▸ bb)).elim

theorem bound {a} (ab : a ∈ B) :
    anchors F U a ⊆ insert w (anchors K B a) := by
  intro b hb
  obtain ⟨bu,e⟩ := mem_anchors.mp hb
  rcases mem_insert.mp (c.sub bu) with rfl | bb
  · exact mem_insert_self ..
  exact mem_insert_of_mem (mem_anchors.mpr ⟨bb,c.edge ab bb e⟩)

theorem interior {a} (ab : a ∈ B) (off : a ∉ D) :
    anchors F U a ⊆ anchors K B a := by
  intro b hb
  apply (mem_insert.mp (c.bound ab hb)).resolve_left
  rintro rfl
  rcases c.le (mem_anchors.mp hb).2 with h | h | h
  · exact c.out h.2.1
  · exact c.out (h.1 ▸ ab)
  exact off h.2.1

theorem low : w ∈ lowPart F 4 U ∧ D ⊆ lowPart F 4 U := by
  refine ⟨mem_filter.mpr ⟨c.mem,show (anchors F U w).card = 4 by rw [c.apex,c.forces.size]⟩,?_⟩
  intro a ad
  have au := (mem_anchors.mp (c.apex.ge ad)).1
  refine mem_filter.mpr ⟨au,le_antisymm ?_ (c.crit.min_degree au)⟩
  exact (card_le_card (c.bound (c.forces.sub ad))).trans
    ((card_insert_le ..).trans (Nat.succ_le_succ (c.forces.small _ ad)))

variable (sub : B ⊆ T) (cap : ∀ a ∈ T, degIn K T a ≤ 5)
include sub cap

theorem retained {a} (ha : a ∈ U) (hi : 5 ≤ degIn F U a) :
    a ∈ B ∧ HighAt K T a ∧ anchors K T a = anchors F U a := by
  have off (l : a ∈ lowPart F 4 U) : False := by have := (mem_filter.mp l).2; omega
  have ab := (mem_insert.mp (c.sub ha)).resolve_left (fun e => off (e.symm ▸ c.low.1))
  have adj : anchors F U a ⊆ anchors K T a :=
    (c.interior ab (fun h => off (c.low.2 h))).trans (filter_subset_filter _ sub)
  exact ⟨ab,⟨sub ab,le_antisymm (cap _ (sub ab)) (hi.trans (card_le_card adj))⟩,
    (eq_of_subset_of_card_le adj ((cap _ (sub ab)).trans hi)).symm⟩

theorem inherits (cl : HighClusters K T) (sp : SparseFours K T) :
    (∀ a ∈ U, degIn F U a ≤ 5) ∧ HighClusters F U ∧ SparseFours F U := by
  have old {a} (h : HighAt F U a) := c.retained sub cap h.1 h.2.ge
  have lift {a b} (ha : HighAt F U a) (hb : HighAt F U b) (e : F.Adj a b) :=
    c.edge (old ha).1 (old hb).1 e
  refine ⟨?_,?_,?_⟩
  · intro a ha
    by_cases hi : 5 ≤ degIn F U a
    · obtain ⟨_,h,eq⟩ := c.retained sub cap ha hi
      change (anchors F U a).card ≤ 5
      rw [← eq]
      exact h.2.le
    omega
  · intro a b x ha hb hx ne ax bx
    have e := cl a b x (old ha).2.1 (old hb).2.1 (old hx).2.1 ne (lift ha hx ax) (lift hb hx bx)
    exact (mem_anchors.mp ((old ha).2.2.le (mem_anchors.mpr ⟨(old hb).2.1.1,e⟩))).2
  intro Q size cq highs y yu yq
  rcases mem_insert.mp (c.sub yu) with rfl | yb
  · have nil : anchors F Q y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨aq,e⟩ := mem_anchors.mp ha
      have high := highs a aq
      have := (mem_filter.mp (c.low.2 (c.apex.le (mem_anchors.mpr ⟨high.1,e⟩)))).2
      have := high.2
      omega
    change (anchors F Q y).card ≤ 1
    simp [nil]
  apply le_trans _ (sp Q size (fun _ ha _ hb ne =>
    lift (highs _ ha) (highs _ hb) (cq _ ha _ hb ne)) (fun _ h => (old (highs _ h)).2.1)
    y (sub yb) yq)
  apply card_le_card
  intro a ha
  obtain ⟨aq,e⟩ := mem_anchors.mp ha
  exact mem_anchors.mpr ⟨aq,c.edge yb (old (highs _ aq)).1 e⟩

end Core
end ThreeEdges.TwoExits
