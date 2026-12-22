import Partition.FourIndex

/-! # A353 v2 VII §3. The set of actual actualRows of a transported four -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D I J : Finset V} {l k n : Lift V} {x y : V}

noncomputable def actualRows (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (l : Lift V) (I : Finset V) : Finset V := by
  classical
  exact univ.filter fun x => ∃ k, ReflTransGen (Transit G p D) l k ∧ x ∈ k.rows I

@[simp] theorem mem_actualRows :
    x ∈ actualRows G p D l I ↔ ∃ k, ReflTransGen (Transit G p D) l k ∧ x ∈ k.rows I := by
  classical
  simp [actualRows]

theorem actualRows_in (path : ReflTransGen (Transit G p D) l k) (I : Finset V) :
    k.rows I ⊆ actualRows G p D l I := fun _ h => mem_actualRows.mpr ⟨k,path,h⟩

theorem Stage.actualRows_eq (g : Stage G p D l) (path : ReflTransGen (Transit G p D) l k)
    (I : Finset V) : actualRows G p D l I = actualRows G p D k I := by
  ext v
  rw [mem_actualRows,mem_actualRows]
  constructor
  · rintro ⟨s,walk,h⟩
    exact ⟨s,(g.terminal _ path).trans walk,h⟩
  rintro ⟨s,walk,h⟩
  exact ⟨s,path.trans walk,h⟩

theorem FourIndex.support (f : FourIndex G l I) (m : Reverse.Minimum G)
    (mem : x ∈ actualRows G p D l I) : x ∈ Partition.support G (l.rows I) := by
  obtain ⟨k,walk,h⟩ := mem_actualRows.mp mem
  exact (f.walk m walk).2 (Or.inl h)

theorem Stage.occupant (g : Stage G p D l) (m : Reverse.Minimum G)
    (f : FourIndex G l I) (mem : x ∈ actualRows G p D l I) (own : x ∈ l.state.B) :
    x ∈ l.rows I := by
  rcases f.support m mem with hit | full
  · exact hit
  exact ((g.tied.stable m).primary.left _ (insert_subset own f.sub) (f.four.insert full)).elim

theorem Stage.clique (g : Stage G p D l) (m : Reverse.Minimum G) (f : FourIndex G l I) :
    G.IsClique (actualRows G p D l I : Set V) := by
  intro x hx y hy ne
  obtain ⟨k,walk,xk⟩ := mem_actualRows.mp hx
  have atK := (f.walk m walk).1
  have yk : y ∈ actualRows G p D k I := (g.actualRows_eq walk I) ▸
    (show y ∈ actualRows G p D l I from hy)
  rcases atK.support m yk with hit | full
  · exact atK.four.isClique xk hit ne
  exact (full _ xk).symm

theorem Stage.index_rows (g : Stage G p D l) (m : Reverse.Minimum G)
    (f : FourIndex G l I) (path : ReflTransGen (Transit G p D) l k) :
    k.rows I = actualRows G p D l I ∩ k.state.B := by
  have atK := (f.walk m path).1
  refine Subset.antisymm (subset_inter (actualRows_in path I) atK.sub) ?_
  rw [g.actualRows_eq path I]
  exact fun _ h => (g.reached m path).occupant m atK (mem_inter.mp h).1 (mem_inter.mp h).2

omit [Fintype V] in
theorem Lift.disjoint (l k : Lift V) (I J : Finset V) :
    Disjoint (l.rows I) (l.rows J) ↔ Disjoint (k.rows I) (k.rows J) := by
  have iff (s : Lift V) : Disjoint (s.rows I) (s.rows J) ↔ Disjoint I J := by
    constructor
    · intro d
      exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp d
        (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)
    intro d
    apply disjoint_left.mpr
    intro v vi vj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp vi
    obtain ⟨b,hb,eq⟩ := mem_image.mp vj
    exact disjoint_left.mp d ha (s.perm.injective eq ▸ hb)
  exact (iff l).trans (iff k).symm

end BK9.V3.Partition
