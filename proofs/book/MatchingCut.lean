import PairReturn
import ExitReduction

/-! # A matching of two edges after deleting a vertex

The reduction works in either orientation and does not require the
ends to be fixed. It only uses the two hypotheses on the highs.
-/
namespace ThreeEdges.TwoExits
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {K F : SimpleGraph V} [DecidableRel K.Adj]
    {S B U T : Finset V} {w u z v t : V}

structure Example12 (K : SimpleGraph V) [DecidableRel K.Adj] (T : Finset V) : Prop where
  crit : CriticalOn K T
  cap : ∀ a ∈ T, degIn K T a ≤ 5
  cl : HighClusters K T
  sp : SparseFours K T
  non : ¬ FiveOreOn K T

def Smaller (V : Type) [DecidableEq V] (n : ℕ) :=
  ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj) (U : Finset V),
    U.card + 4 ≤ n ∧ Example12 F U

theorem Triple.smaller [Finite V] (h : Triple K T S B w u z v t) : Smaller V T.card := by
  classical
  obtain ⟨U,F,d⟩ := h.extract
  refine ⟨F,_,U,?_,d.crit,d.cap h,d.clusters h,d.sparse h,d.nonOre h⟩
  have dis := disjoint_insert_left.mpr ⟨h.wb,h.dis⟩
  have four : 4 ≤ B.card := by
    have sub : insert z (insert t (anchors K B w)) ⊆ B := insert_subset
      (mem_cutEdges.mp h.uz).2.1 (insert_subset (mem_cutEdges.mp h.vt).2.1 (filter_subset ..))
    have nz : z ∉ anchors K B w := fun k => h.miss (mem_anchors.mp k).2
    have nt : t ∉ anchors K B w := fun k => h.reverse.miss (mem_anchors.mp k).2
    have le := card_le_card sub
    simpa [h.ne,nz,nt,show (anchors K B w).card = 2 from h.two] using le
  rw [h.all,card_union_of_disjoint dis]
  exact Nat.add_le_add (card_le_card d.sub) four

namespace Boundary
variable (h : Boundary K T S B w u z v t)
include h

/-- If both prospective neighbourhoods were cliques, w and the
three common neighbours would be a high four with an outside triple contact. -/
theorem gap (diff : u ≠ v) (sp : SparseFours K T) (s : Split K S B w) :
    ¬ CliqueOn K (insert u (anchors K S w)) ∨ ¬ CliqueOn K (insert v (anchors K S w)) := by
  by_contra! bad
  obtain ⟨cu,cv⟩ := bad
  let N := anchors K S w
  have ns : N ⊆ S := filter_subset ..
  have size : N.card = 3 := s.three
  have us := (mem_cutEdges.mp h.uz).1
  have vs := (mem_cutEdges.mp h.vt).1
  have out {a b} (ab : (a,b) ∈ cutEdges K S B) : a ∉ N := by
    obtain ⟨i,j,e⟩ := mem_cutEdges.mp ab
    exact fun k => (avoids h.crit h.cov h.wt h.dis h.left h.right h.cut (h.cap _ h.wt) i j e).1
      (mem_anchors.mp k).2
  have un := out h.uz
  have vn := out h.vt
  have wn : w ∉ N := fun k => h.ws (ns k)
  have nw {a} (k : a ∈ S) : a ≠ w := fun e => h.ws (e ▸ k)
  have Q : CliqueOn K (insert w N) := by
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl | i
    · exact (mem_anchors.mp ((mem_insert.mp hb).resolve_left ne.symm)).2
    rcases mem_insert.mp hb with rfl | j
    · exact (mem_anchors.mp i).2.symm
    exact cu _ (mem_insert_of_mem i) _ (mem_insert_of_mem j) ne
  have sizeQ : (insert w N).card = 4 := by rw [card_insert_of_notMem wn,size]
  have ut := h.all.ge (mem_union_left _ (mem_insert_of_mem us))
  have vt := h.all.ge (mem_union_left _ (mem_insert_of_mem vs))
  have ua (a) (i : a ∈ N) := cu u (mem_insert_self ..) a (mem_insert_of_mem i)
    (fun e => un (e.symm ▸ i))
  have hi (a) (i : a ∈ insert w N) : HighAt K T a := by
    rcases mem_insert.mp i with rfl | k
    · exact ⟨h.wt,h.high⟩
    have at' := h.all.ge (mem_union_left _ (mem_insert_of_mem (ns k)))
    have inc : insert u (insert v ((insert w N).erase a)) ⊆ anchors K T a := by
      refine insert_subset (mem_anchors.mpr ⟨ut,(ua a k).symm⟩)
        (insert_subset (mem_anchors.mpr ⟨vt,cv a (mem_insert_of_mem k) v (mem_insert_self ..)
          (fun e => vn (e ▸ k))⟩) ?_)
      intro b hb
      obtain ⟨ne,bq⟩ := mem_erase.mp hb
      exact mem_anchors.mpr ⟨h.all.ge (mem_union_left _ (insert_subset_insert w ns bq)),
        Q _ (mem_insert_of_mem k) _ bq ne.symm⟩
    refine ⟨at',le_antisymm (h.cap _ at') ?_⟩
    have uo : u ∉ insert w N := by simp [nw us,un]
    have vo : v ∉ insert w N := by simp [nw vs,vn]
    have le := card_le_card inc
    rw [card_insert_of_notMem (by simp [diff,uo]),card_insert_of_notMem (by simp [vo]),
      card_erase_of_mem (mem_insert_of_mem k),sizeQ] at le
    exact le
  have le := sp _ sizeQ Q hi u ut (by simp [nw us,un])
  have inc : N ⊆ anchors K (insert w N) u := fun a k => mem_anchors.mpr ⟨mem_insert_of_mem k,ua a k⟩
  have := (card_le_card inc).trans le
  omega

theorem oriented [Finite V] (diff : u ≠ v) (cl : HighClusters K T)
    (sp : SparseFours K T) (s : Split K S B w) : Smaller V T.card := by
  rcases h.gap diff sp s with g | g
  · exact Triple.smaller (show Triple K T S B w u z v t from ⟨h,s.two,diff,g,cl,sp⟩)
  exact Triple.smaller (show Triple K T S B w v t u z from ⟨h.reverse,s.two,diff.symm,g,cl,sp⟩)

theorem matching [Finite V] (diff : u ≠ v) (cl : HighClusters K T)
    (sp : SparseFours K T) : Smaller V T.card := by
  rcases (rigid h.crit h.cov h.wt h.dis h.left h.right h.cut (h.cap _ h.wt)).2 with s | s
  · exact h.oriented diff cl sp s
  have flip : Boundary K T B S w z u t v :=
    ⟨h.crit,h.cap,h.wt,h.cov.trans (union_comm ..),h.dis.symm,(crossing_comm ..).trans h.cut,
      cutEdges_swap h.uz,cutEdges_swap h.vt,diff⟩
  exact flip.oriented h.ne cl sp s

end Boundary
end ThreeEdges.TwoExits

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel F.Adj] {P : Policy V} {r t : Sides V}
    {b : Bool} {T S B : Finset V} {K : Holds V} {w u z v a : V}

/-- Specialize with S = (W - x) ∩ T at first return. No assumption
on which ends release or which are fixed is needed. -/
theorem matching_return (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
    (h : Boundary F T S B w u z v a) (diff : u ≠ v) : Smaller V T.card :=
  h.matching diff (clusters m cur f sel) (sparse_fours m sel cur f)

#print axioms matching_return
end ThreeEdges.Support.Policy
