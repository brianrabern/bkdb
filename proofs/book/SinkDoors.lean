import SinkWitnesses
import PaletteCut

/-! # How many departures can open the same component for one spare? -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj] {c : V → ℕ}

/-- A legal exchange leaving at least one hole on C. -/
def Opens (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (C : Finset V) (x i : V) :=
  (∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj) (W : Finset V),
    P.Departure G r K s b x i J W) ∧
  (P.chosen G r).current K (exchange s b x i) ∧
  ¬ Disjoint C (P.holes G r K (exchange s b x i) b)

noncomputable def withoutPart (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (D C : Finset V) := slice G s b (D \ C)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (h : P.Trim G r K s b D) (comp : Component G D C)

omit [Fintype V] in
theorem outside_paint (col : FourOn G (slice G s b (D.erase z)) c) (zc : z ∈ C) :
    FourOn G (withoutPart G s b D C) c := by
  have inc : withoutPart G s b D C ⊆ slice G s b (D.erase z) :=
    union_subset_union Subset.rfl (fun v k => mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp k).2 (e ▸ zc),(mem_sdiff.mp k).1⟩)
  exact ⟨fun _ k => col.bound _ (inc k),fun _ k _ l => col.valid _ (inc k) _ (inc l)⟩

omit [Fintype V] in
theorem erase_cover (out : i ∉ A) (bad : ¬ ColOn G (insert i (A.erase x)) 4)
    (col : FourOn G A c) : range 4 ⊆ (anchors G (A.erase x) i).image c := by
  intro a k
  by_contra no
  obtain ⟨e,g,_⟩ := Palette.clash (mem_range.mp k) bad
    (show insert i (A.erase x) = insert i (A.erase x ∪ ∅) by simp)
    (by simp [out]) (by simp)
    (c := c) ⟨fun _ l => col.bound _ (mem_of_mem_erase l),
      fun _ l _ n => col.valid _ (mem_of_mem_erase l) _ (mem_of_mem_erase n)⟩
    (d := c) (by simp [Palette.Paint]) (fun u l e eq =>
      no (mem_image.mpr ⟨u,mem_anchors.mpr ⟨l,e⟩,eq⟩)) (by simp)
  exact notMem_empty _ (mem_cutEdges.mp g).2.1

namespace Opens
variable (a : P.Opens G r K s b C x i)
include a

theorem step : P.Move G r K b s (exchange s b x i) := by
  obtain ⟨J,dec,W,d⟩ := a.1
  exact ⟨J,dec,W,x,i,d,rfl,a.2.1⟩

include m in
theorem data : Release G (s b) x ∧ G.Adj i x ∧ i ∉ s b ∧ degIn G (s b) i ≤ 6 := by
  obtain ⟨J,dec,W,d⟩ := a.1
  have rel := (d.enters m a.2.1).1
  have five := ((a.2.1.1.1.1 b).1.opposite (m.degree_le _) rel.1 rel.2).1
  have le := degIn_mono (G := G) (show (s b).erase x ⊆ exchange s b x i b by
    simp only [exchange,↓reduceIte]; exact subset_insert ..) i
  have n := K6Free.degIn_insert_of_notMem (G := G) (x := i) (notMem_erase x (s b))
  rw [insert_erase (d.source m).1] at n
  exact ⟨d.source m,(mem_anchors.mp d.hit).2.symm,d.outside,by split_ifs at n <;> omega⟩

include m sel sink h comp in
theorem blocked (bad : ¬ ColOn G (slice G (exchange s b x i) b D) 4) :
    ¬ ColOn G (insert i ((withoutPart G s b D C).erase x)) 4 := by
  let t := exchange s b x i
  have path := ReflTransGen.single a.step
  have same := fixed_eq m sel sink path
  obtain ⟨A,sub,k⟩ := core_inside (h.sub.trans same.ge) bad
  have dis : Disjoint A C := by
    by_contra no
    obtain ⟨v,va,vc⟩ := not_disjoint_iff.mp no
    exact a.2.2 (component_clear m sel (sink_again sink path)
      (comp.sub.trans (h.sub.trans same.ge)) comp.conn vc (k.seen va))
  intro paint
  apply k.bad
  refine colOn_of_subgraph paint ?_ (fun _ _ _ _ e => e)
  intro v l
  rcases mem_union.mp l with g|g
  · obtain ⟨vt,n⟩ := mem_sdiff.mp g
    rw [same] at n
    simp only [exchange,↓reduceIte,mem_insert] at vt
    rcases vt with rfl|r
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp r).1,mem_union_left _
      (mem_sdiff.mpr ⟨(mem_erase.mp r).2,n⟩)⟩)
  exact mem_insert_of_mem (mem_erase.mpr
    ⟨fun e => (mem_filter.mp (h.sub (sub g))).2 (e.symm ▸ (a.data m).1),
     mem_union_right _ (mem_sdiff.mpr ⟨sub g,disjoint_left.mp dis g⟩)⟩)
end Opens

omit [Fintype V] in
/-- For every colouring of the exterior the spare must see all
four colours even after deleting *all* the possible departures. -/
theorem common_four (out : i ∉ A) (col : FourOn G A c) (non : Q.Nonempty)
    (inj : Set.InjOn c ↑Q)
    (bad : ∀ x ∈ Q, ¬ ColOn G (insert i (A.erase x)) 4) :
    range 4 ⊆ (anchors G (A \ Q) i).image c := by
  intro a k
  have choose : ∃ x ∈ Q, ∀ y ∈ Q, c y = a → y = x := by
    by_cases e : a ∈ Q.image c
    · obtain ⟨x,h,rfl⟩ := mem_image.mp e
      exact ⟨x,h,fun _ l eq => inj l h eq⟩
    obtain ⟨x,h⟩ := non
    exact ⟨x,h,fun y l eq => (e (mem_image.mpr ⟨y,l,eq⟩)).elim⟩
  obtain ⟨x,h,only⟩ := choose
  obtain ⟨y,l,eq⟩ := mem_image.mp (erase_cover out (bad x h) col k)
  obtain ⟨u,e⟩ := mem_anchors.mp l
  exact mem_image.mpr ⟨y,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_of_mem_erase u,
    fun g => (mem_erase.mp u).1 (only _ g eq)⟩,e⟩,eq⟩

#print axioms Opens.blocked
#print axioms common_four
end ThreeEdges.Support.Policy
