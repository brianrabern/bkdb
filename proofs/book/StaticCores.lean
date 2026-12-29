import ShuffleProfile

/-! # A static transversal criterion for the entire profile -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

/-- A minimal fixed obstruction at any position with the given profile.
No move or reachability test occurs in this definition. -/
def Pattern (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V)
    (K : Holds V) (s : Sides V) (b : Bool) (D : Finset V) : Prop :=
  ∃ t, P.profile G r K t b = P.profile G r K s b ∧ CoreAt G t b D

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

theorem paint_profile (eq : P.profile G r K s b = P.profile G r K t b)
    (df : D ⊆ fixed G s b) (safe : ∀ z ∈ D, ¬ P.Exposed G r K s b z)
    (paint : ColOn G (slice G s b D) 4) : ColOn G (slice G t b D) 4 := by
  obtain ⟨p,_,_,sub,edge⟩ := static_map m sel eq df safe
  obtain ⟨c,h,k⟩ := paint
  exact ⟨c ∘ p,fun _ i => h _ (sub _ i),fun _ i _ j a => k _ (sub _ i) _ (sub _ j) (edge _ i _ j a)⟩

theorem Pattern.occurs (h : P.Pattern G r K s b D)
    (eq : P.profile G r K t b = P.profile G r K s b) :
    CoreAt G t b D ↔ ∀ z ∈ D, ¬ P.Exposed G r K t b z := by
  obtain ⟨u,k,a⟩ := h
  have same := k.trans eq.symm
  have sub := a.sub.trans (congrArg Prod.fst same).le
  refine ⟨fun c _ z => c.unexposed m sel z,fun safe => ⟨sub,?_,?_⟩⟩
  · exact fun paint => a.bad (paint_profile m sel same.symm sub safe paint)
  intro C small
  exact paint_profile m sel same (small.1.trans a.sub)
    (fun _ z => a.unexposed m sel (small.1 z)) (a.proper _ small)

theorem Pattern.antichain (h : P.Pattern G r K s b D)
    (k : P.Pattern G r K s b C) (sub : C ⊆ D) : C = D := by
  obtain ⟨u,e,a⟩ := h
  have c := (k.occurs m sel e).mpr (fun _ i => a.unexposed m sel (sub i))
  exact by_contra fun ne => c.bad (a.proper C (ssubset_of_subset_of_ne sub ne))

/-- To colour a side it is necessary and sufficient to hit each
pattern of its profile by a fixed vertex exposed to some trial. -/
theorem static_transversal (eq : P.profile G r K t b = P.profile G r K s b) :
    ColOn G (t b) 4 ↔ ∀ D, P.Pattern G r K s b D → ∃ z ∈ D, P.Exposed G r K t b z := by
  classical
  constructor
  · intro paint D d
    by_contra! no
    have h := (d.occurs m sel eq).mpr no
    exact h.bad (colOn_of_subgraph paint
      (show slice G t b D ⊆ t b from union_subset sdiff_subset (h.sub.trans (filter_subset ..)))
      (fun _ _ _ _ a => a))
  intro hit
  by_contra bad
  have all : slice G t b (fixed G t b) = t b := by
    rw [slice,union_comm,union_sdiff_of_subset (show fixed G t b ⊆ t b from filter_subset ..)]
  obtain ⟨D,_,a⟩ := core_inside (D := fixed G t b) Subset.rfl (by rwa [all])
  obtain ⟨z,h,ex⟩ := hit D ⟨t,eq,a⟩
  exact a.unexposed m sel h ex

/-- Within a sink the same criterion uses a fixed number of holes. -/
theorem sink_transversal (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t) :
    ColOn G (t b) 4 ↔ ∀ D, P.InCatalogue G r K s b D → ¬ Disjoint D (P.holes G r K t b) := by
  classical
  constructor
  · intro paint D d clear
    have h := (catalogue_iff m sel sink path d).mpr clear
    exact h.bad (colOn_of_subgraph paint
      (show slice G t b D ⊆ t b from union_subset sdiff_subset (h.sub.trans (filter_subset ..)))
      (fun _ _ _ _ a => a))
  intro hit
  by_contra bad
  have all : slice G t b (fixed G t b) = t b := by
    rw [slice,union_comm,union_sdiff_of_subset (show fixed G t b ⊆ t b from filter_subset ..)]
  obtain ⟨D,_,a⟩ := core_inside (D := fixed G t b) Subset.rfl (by rwa [all])
  exact hit D ⟨t,path,a⟩ (a.clear m sel (sink_again sink path))

#print axioms Pattern.antichain
#print axioms static_transversal
#print axioms sink_transversal
end ThreeEdges.Support.Policy
