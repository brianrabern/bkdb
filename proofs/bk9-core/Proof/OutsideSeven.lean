import SmallWitness
import WitnessReduction

/-! # Outside neighbours at a full seven, XV §2 -/

namespace BK9.V3.Slots.Displays.WitnessPlacement
open Finset SimpleGraph HighLabels
open scoped Classical
variable {V N A : Type*} [DecidableEq V] [Fintype V] {G J K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel K.Adj]
    {F : Restriction A N V} {D : Displays G F}
    {S R T : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}
    {s : A} {x y a b : V} {n : N}
    (q : D.WitnessPlacement s J S P)

include q
omit [DecidableRel K.Adj] in
theorem full_external (inc : J ≤ G) (bound : ∀ v, G.degree v ≤ 9)
    (clique : ∀ n, (F.site n).seven = true → CliqueOn G (F.site n).carrier)
    (hx : OffHigh J S P x) (xn : x ∈ F.family.pool n) (full : F.family.occupancy n = 3)
    (e : G.Adj x y) (out : y ∉ (F.site n).carrier) :
    y ∈ anchors J S x := by
  have seven : (F.site n).seven = true := by
    rcases F.pool_sizes n with h | h
    · exact h.1
    · omega
  obtain ⟨_,mx⟩ := q.moving hx
  have four := D.current_four s n x ⟨mx.1,xn⟩ seven
  have sub : anchors J S x ∪ ((F.site n).carrier \ F.H s) ⊆ G.neighborFinset x := by
    intro v hv
    rw [G.mem_neighborFinset]
    rcases mem_union.mp hv with mem | mem
    · exact inc (mem_anchors.mp mem).2
    obtain ⟨vc,no⟩ := mem_sdiff.mp mem
    exact clique _ seven _ (in_carrier xn) _ vc (fun eq => no (eq ▸ q.inside hx.1.1))
  have dis : Disjoint (anchors J S x) ((F.site n).carrier \ F.H s) :=
    Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (q.inside (mem_anchors.mp h).1)
  have eq := eq_of_subset_of_card_le sub (by
    have deg : (anchors J S x).card = 5 := hx.1.2
    rw [card_union_of_disjoint dis,deg,G.card_neighborFinset_eq_degree]
    have := bound x
    omega)
  have mem := (G.mem_neighborFinset x y).mpr e
  rw [← eq] at mem
  exact (mem_union.mp mem).resolve_right (fun h => out (mem_sdiff.mp h).1)

omit [DecidableRel K.Adj] in
theorem empty_of_contacts (inc : J ≤ G) (bound : ∀ v, G.degree v ≤ 9)
    (clique : ∀ n, (F.site n).seven = true → CliqueOn G (F.site n).carrier)
    (hx : OffHigh J S P x) (xn : x ∈ F.family.pool n) (full : F.family.occupancy n = 3)
    (sub : T ⊆ (F.site n).carrier) (free : ¬ triangular G (anchors J S x \ T)) :
    x ∈ (D.node n).empty := by
  obtain ⟨_,mx⟩ := q.moving hx
  refine mem_filter.mpr ⟨xn,full,⟨s,mx.1⟩,?_⟩
  intro U tr e dis
  apply free
  refine ⟨U,?_,tr⟩
  intro v hv
  have out := Finset.disjoint_left.mp dis hv
  exact mem_sdiff.mpr ⟨q.full_external inc bound clique hx xn full (e _ hv) out,
    fun k => out (sub k)⟩

end BK9.V3.Slots.Displays.WitnessPlacement
