import BlankSupport

/-! # Simultaneously separate every blank, including along fixed paths -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {Y B X C : Finset V} {x y : V}

/-- On any nonempty subset of the blanks one can leave all but one
deleted and still see every neighbour of that one in a witness. -/
def Packed (G : SimpleGraph V) (X B : Finset V) :=
  ∀ A ⊆ B, A.Nonempty → ∃ v ∈ A, ∀ z ∈ X, G.Adj v z →
    Seen G (X \ A.erase v) z

omit [Fintype V] [DecidableRel G.Adj] in
theorem Packed.add (pack : Packed G X B) (sub : B ⊆ X \ Y)
    (inside : Y ⊆ X)
    (cover : ∀ z ∈ X, G.Adj x z → Seen G Y z) :
    Packed G X (insert x B) := by
  intro A a pos
  by_cases yes : x ∈ A
  · refine ⟨x,yes,?_⟩
    intro z h e
    obtain ⟨J,W,j,w⟩ := cover z h e
    refine ⟨J,W,⟨j.sub.trans ?_,j.edges,j.critical⟩,w⟩
    intro u k
    refine mem_sdiff.mpr ⟨inside k,?_⟩
    intro t
    obtain ⟨ne,ua⟩ := mem_erase.mp t
    exact (mem_sdiff.mp (sub ((mem_insert.mp (a ua)).resolve_left ne))).2
      k
  exact pack A (fun v h => (mem_insert.mp (a h)).resolve_left (fun e => yes (e ▸ h))) pos

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

/-- We may preserve any already packed subset of the blanks. No
further exchanges between the sides are needed. -/
theorem BestPaint.pack (p : P.BestPaint G r K s b Y) (sub : B ⊆ s b \ Y)
    (good : Packed G (s b) B) :
    ∃ Z, P.BestPaint G r K s b Z ∧ B ⊆ s b \ Z ∧ Packed G (s b) (s b \ Z) := by
  classical
  let H := (s b).powerset.filter fun A =>
    B ⊆ A ∧ Packed G (s b) A ∧ ∃ Z, P.BestPaint G r K s b Z ∧ A ⊆ s b \ Z
  have base : B ∈ H := mem_filter.mpr ⟨mem_powerset.mpr (sub.trans sdiff_subset),
    Subset.rfl,good,Y,p,sub⟩
  obtain ⟨A,h,maximal⟩ := exists_max_image H card ⟨B,base⟩
  obtain ⟨_,ba,ok,Z,q,az⟩ := mem_filter.mp h
  refine ⟨Z,q,ba.trans az,?_⟩
  suffices s b \ Z ⊆ A from (Subset.antisymm this az).symm ▸ ok
  intro x hx
  by_contra out
  obtain ⟨v,hv,rel,trial,cover⟩ := q.cover m sel hx
  have rest : A ⊆ s b \ insert x Z := by
    intro u hu
    obtain ⟨us,n⟩ := mem_sdiff.mp (az hu)
    exact mem_sdiff.mpr ⟨us,fun k => n ((mem_insert.mp k).resolve_left (fun e => out (e ▸ hu)))⟩
  have vs := insert_subset (mem_sdiff.mp hx).1 q.sub
  have fresh : v ∉ A := fun k => (mem_sdiff.mp (rest k)).2 hv
  have live : insert v A ⊆ s b \ (insert x Z).erase v :=
    insert_subset (mem_sdiff.mpr ⟨rel.1,notMem_erase _ _⟩)
      (rest.trans (sdiff_subset_sdiff Subset.rfl (erase_subset ..)))
  have le := maximal (insert v A) (mem_filter.mpr
    ⟨mem_powerset.mpr (live.trans sdiff_subset),ba.trans (subset_insert ..),
      ok.add rest vs cover,
      _,trial,live⟩)
  rw [card_insert_of_notMem fresh] at le
  omega

theorem BestPaint.separate (p : P.BestPaint G r K s b Y) :
    ∃ Z, P.BestPaint G r K s b Z ∧ Packed G (s b) (s b \ Z) := by
  obtain ⟨Z,q,_,ok⟩ := p.pack m sel (empty_subset _) (by
    intro A sub pos
    obtain ⟨u,h⟩ := pos
    exact (notMem_empty u (sub h)).elim)
  exact ⟨Z,q,ok⟩

omit m sel [Fintype V] [DecidableRel G.Adj] in
theorem Packed.independent (pack : Packed G X B) (sub : B ⊆ X)
    (hx : x ∈ B) (hy : y ∈ B) : ¬ G.Adj x y := by
  intro edge
  obtain ⟨v,h,a⟩ := pack {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp)
  rcases mem_insert.mp h with rfl | k
  · obtain ⟨_,_,j,w⟩ := a y (sub hy) edge
    exact (mem_sdiff.mp (j.sub w)).2 (by simp [edge.ne.symm])
  rw [mem_singleton.mp k] at a
  obtain ⟨_,_,j,w⟩ := a x (sub hx) edge.symm
  exact (mem_sdiff.mp (j.sub w)).2 (by simp [edge.ne])

variable (p : P.BestPaint G r K s b Y) (pack : Packed G (s b) (s b \ Y))
    (fc : C ⊆ fixed G s b) (conn : ConnOn G C)
include p pack fc conn

/-- A fixed component touched by a blank is completely free of holes. -/
theorem Packed.clear {z : V} (hx : x ∈ s b \ Y) (hz : z ∈ C) (xz : G.Adj x z) :
    Disjoint C (P.holes G r K s b) := by
  classical
  obtain ⟨v,h,a⟩ := pack {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _)
  rw [mem_singleton.mp h] at a
  have seen := a z (mem_filter.mp (fc hz)).1 xz
  simp only [erase_singleton,sdiff_empty] at seen
  exact component_clear m sel p.sink fc conn hz seen

/-- No two blanks can even be joined through fixed vertices. -/
theorem Packed.unique {u z : V} (hx : x ∈ s b \ Y) (hy : y ∈ s b \ Y)
    (hu : u ∈ C) (hz : z ∈ C) (xu : G.Adj x u) (yz : G.Adj y z) : x = y := by
  classical
  by_contra ne
  obtain ⟨v,h,a⟩ := pack {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp)
  rcases mem_insert.mp h with rfl | k
  · obtain ⟨J,W,j,w⟩ := a u (mem_filter.mp (fc hu)).1 xu
    have f : Witness G (s b) J W := ⟨j.sub.trans sdiff_subset,j.edges,j.critical⟩
    have yw := fixed_contact m p.cur f fc conn hu w hz yz.symm (p.release hy m sel)
    exact (mem_sdiff.mp (j.sub yw)).2 (by simp [Ne.symm ne])
  rw [mem_singleton.mp k] at a
  obtain ⟨J,W,j,w⟩ := a z (mem_filter.mp (fc hz)).1 yz
  have f : Witness G (s b) J W := ⟨j.sub.trans sdiff_subset,j.edges,j.critical⟩
  have xw := fixed_contact m p.cur f fc conn hz w hu xu.symm (p.release hx m sel)
  exact (mem_sdiff.mp (j.sub xw)).2 (by simp [ne])

#print axioms BestPaint.pack
#print axioms Packed.unique
#print axioms Packed.clear
end ThreeEdges.Support.Policy
