import BlockSeparation
import DeletionCut

/-! # When a low edge separates a vertex deletion -/
namespace ThreeEdges.LowShore
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B D H S T : Finset V} {x y u v z : V} {c : V → ℕ}

/-- The two edges of the cut leave different ends of D. Neither end
is adjacent to the pivot. -/
def EdgeCutAt (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (x : V) :=
    ∃ L R, S.erase x = L ∪ R ∧ Disjoint L R ∧ L.Nonempty ∧ R.Nonempty ∧
      crossing G L R = 2 ∧ D ⊆ L ∧
      (∀ u ∈ D, ¬G.Adj u x ∧ degIn G R u = 1)

theorem split_edge (crit : CriticalOn G S) (low : D ⊆ lowPart G 4 S)
    (cl : CliqueOn G D) (two : D.card = 2) (hx : x ∈ S \ D)
    (cap : degIn G S x ≤ 5) (no : ¬ConnOn G ((S \ D).erase x)) :
    EdgeCutAt G S D x := by
  have t := two_connected_clique cl
  have ds := low.trans (filter_subset ..)
  obtain ⟨A,p,h⟩ := find_side crit low t hx cap no
  let B := ((S \ D) \ A).erase x
  have free (u) (i : u ∈ D) : ¬G.Adj u x := by
    intro e
    have a := (split_cost crit low t hx cap no i).2
    have r := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) u
    rw [union_sdiff_of_subset ds,(mem_filter.mp (low i)).2] at r
    have := cl.degIn_add_one i
    have : 0 < degIn G D x := degIn_pos_iff.mpr ⟨_,i,e.symm⟩
    omega
  have eq (u) (i : u ∈ D) : degIn G B u = 1 := by
    have a : anchors G B u = anchors G ((S \ D) \ A) u := by
      ext v
      simp only [B,mem_anchors,mem_erase]
      have := free _ i
      grind
    exact (congrArg card a).trans (p.pattern h i).2
  have nil (v) (i : v ∈ A) : degIn G B v = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro r
    obtain ⟨z,k,e⟩ := degIn_pos_iff.mp r
    obtain ⟨n,j⟩ := mem_erase.mp k
    exact n (p.sep v i z (mem_sdiff.mp j).1 (mem_sdiff.mp j).2 e)
  have dis : Disjoint D A := disjoint_sdiff.mono_right p.sub
  have cross : crossing G (D ∪ A) B = 2 := by
    rw [crossing_comm,crossing,sum_union dis,sum_eq_zero nil,sum_congr rfl eq]
    simp [two]
  obtain ⟨v,_,z,j,o,n,_⟩ := h
  obtain ⟨_,_,y,l,_⟩ := p.touch
  refine ⟨D ∪ A,B,?_,?_,⟨y,mem_union_right _ l⟩,
    ⟨z,mem_erase.mpr ⟨n,mem_sdiff.mpr ⟨j,o⟩⟩⟩,cross,subset_union_left,
    fun u i => ⟨free u i,eq u i⟩⟩
  · have := p.sub
    have := p.off
    obtain ⟨_,_⟩ := mem_sdiff.mp hx
    ext v
    simp only [B,mem_erase,mem_union,mem_sdiff]
    grind
  exact disjoint_left.mpr fun _ k l =>
    (mem_union.mp k).elim (mem_sdiff.mp (mem_sdiff.mp (mem_of_mem_erase l)).1).2
      (mem_sdiff.mp (mem_of_mem_erase l)).2

open ThreeEdges.TwoExits

theorem edge_complement [Finite V] (m : Example12 G S) (least : ¬ Smaller V S.card)
    (low : D ⊆ lowPart G 4 S) (cl : CliqueOn G D) (two : D.card = 2) :
    TwoConnOn G (S \ D) := by
  refine ⟨complement_connected m.crit.crit low (two_connected_clique cl).1,fun x k => ?_⟩
  by_contra n
  have xs := (mem_sdiff.mp k).1
  obtain ⟨_,_,cov,dis,l,r,c,_⟩ := split_edge m.crit low cl two k (m.cap _ xs) n
  exact least (m.reduce xs cov dis l r c)

#print axioms split_edge
#print axioms edge_complement
end ThreeEdges.LowShore
