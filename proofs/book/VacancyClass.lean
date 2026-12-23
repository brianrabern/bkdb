import VacancyTurns

/-! # A vacancy moves within one class on the side it enters -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {s t u : Sides V} {b : Bool} {x y z : V}
    {D : Finset V}

abbrev Key (V : Type) := Finset (Finset V)

noncomputable def key (P : Policy V) (G : SimpleGraph V) (s : Sides V) (b : Bool) (v : V) :
    Key V := by
  classical
  exact univ.filter fun D => P.has G s b D ∧ v ∈ D

omit [DecidableRel G.Adj] in
@[simp] theorem mem_key : D ∈ P.key G s b x ↔ P.has G s b D ∧ x ∈ D := by
  classical
  simp [key]

/-- On a side with a nonempty key, inserting the vacancy makes a five. -/
theorem blocked (h : Gap G t y) (eq : P.upper G t = P.upper G s)
    (free : Free G (s b)) (k : D ∈ P.key G s b y) :
    Face G (t b) (D ∩ t b) ∧ carrier G (D ∩ t b) = D ∧
    G.IsNClique 5 (insert y (D ∩ t b)) := by
  obtain ⟨a,d⟩ := mem_key.mp k
  obtain ⟨f,e⟩ := (transfer_record free eq.symm a).occupants (h.prim b).left
  have c := (mem_carrier.mp (show y ∈ carrier G (D ∩ t b) by rwa [e])).resolve_left
    (fun r => h.out _ (mem_inter.mp r).2)
  exact ⟨f,e,f.four.insert c⟩

theorem open_iff (h : Gap G t y) (eq : P.upper G t = P.upper G s)
    (free : Free G (s b)) (a : P.Backed G t) :
    Free G (insert y (t b)) ↔ P.key G s b y = ∅ := by
  constructor
  · intro ok
    apply eq_empty_of_forall_notMem
    intro D k
    exact ok _ (insert_subset_insert _ inter_subset_right) (blocked h eq free k).2.2
  intro empty
  by_contra no
  obtain ⟨R,sub,q⟩ := four_of_activation (h.prim b).left no
  have inc := sub.trans (filter_subset ..)
  have c : Completes G R y := fun _ hv => (mem_anchors.mp (sub hv)).2
  have d := mem_carrier.mpr (show y ∈ R ∨ Completes G R y from .inr c)
  have hasR : P.has G t b (carrier G R) :=
    ⟨a.vacant h inc q (contained ..) d,R,⟨inc,q,y,c⟩,rfl⟩
  exact notMem_empty _ (empty ▸ (mem_key.mpr
    ⟨transfer_record (h.prim _).left eq hasR,d⟩ : carrier G R ∈ P.key G s b y))

inductive Walk (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) (x : V) :
    Sides V → V → Prop where
  | start (h : Gap G s x) : Walk P G s x s x
  | more {t u : Sides V} {y z : V} {b : Bool} (w : Walk P G s x t y) (g : Gap G u z) (eq : P.upper G u = P.upper G s)
      (e : u b = (insert y (t b)).erase z) (o : u (!b) = t (!b)) (old : z ∈ t b)
      (k : P.key G s b y = P.key G s b z) (used : P.key G s b y ≠ ∅) :
      Walk P G s x u z

namespace Walk
variable (w : P.Walk G s x t y)
include w

theorem start_gap : Gap G s x := by induction w <;> assumption
theorem gap : Gap G t y := by cases w <;> assumption
theorem eq : P.upper G t = P.upper G s := by cases w <;> first | rfl | assumption

theorem backed (p : P.Peak G s) : P.Backed G t := by
  intro i D no
  obtain ⟨E,h,le⟩ := p.1 i D no
  exact ⟨E,transfer_record (w.start_gap.prim _).left w.eq.symm h,le⟩

theorem free (p : P.Peak G s) (i : Bool) :
    Free G (insert y (t i)) ↔ P.key G s i y = ∅ :=
  open_iff w.gap w.eq (w.start_gap.prim _).left (w.backed p)

theorem advance (m : Reverse.Minimum G) (p : P.Peak G s) (d : Turn G (t b) y z) :
    ∃ u, P.Walk G s x u z ∧ u b = (insert y (t b)).erase z ∧
      u (!b) = t (!b) ∧ P.key G s b y = P.key G s b z := by
  obtain ⟨u,g,e,o⟩ := d.step w.gap
  have ext : P.Ext G s t := ⟨w.eq.ge,fun _ _ _ h =>
    transfer_record (w.start_gap.prim _).left w.eq.symm h⟩
  have eq := p.2 _ _ g (ext.trans (d.grow m w.gap (w.backed p) e o))
  have k : P.key G s b y = P.key G s b z := by
    ext A
    rw [mem_key,mem_key]
    refine and_congr_right fun a => ?_
    obtain ⟨f,r⟩ := (transfer_record (w.start_gap.prim _).left w.eq.symm a).occupants
      (w.gap.prim b).left
    constructor
    · intro hy
      have five := (blocked w.gap w.eq (w.start_gap.prim _).left (mem_key.mpr ⟨a,hy⟩)).2.2
      have mem := touch w.gap d (insert_subset_insert _ inter_subset_right) five
      have ne : z ≠ y := fun h => w.gap.out b (h ▸ d.old)
      exact (mem_inter.mp ((mem_insert.mp mem).resolve_left ne)).1
    intro hz
    obtain ⟨v,c⟩ := f.extendsTo
    have hit := (w.gap.prim b).replaces m (w.gap.hole b) d.blocked d.free d.same
      f.sub f.four (mem_inter.mpr ⟨hz,d.old⟩) c
    exact r ▸ mem_carrier.mpr (.inr hit)
  exact ⟨u,.more w g eq e o d.old k (fun h => d.blocked ((w.free p b).mpr h)),e,o,k⟩

end Walk

noncomputable def holesAt (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (x : V) : Finset V := by
  classical
  exact univ.filter fun v => ∃ t, P.Walk G s x t v

@[simp] theorem mem_holesAt : y ∈ P.holesAt G s x ↔ ∃ t, P.Walk G s x t y := by
  classical
  simp [holesAt]

noncomputable def group (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (x : V) (b : Bool) (K : Key V) :=
  (P.holesAt G s x).filter fun v => P.key G s b v = K

variable {K : Key V}

theorem Walk.live (w : P.Walk G s x t y) (k : P.key G s b y = K) :
    y ∈ P.group G s x b K := mem_filter.mpr ⟨mem_holesAt.mpr ⟨t,w⟩,k⟩

/-- A turn swaps two reachable vertices with the same key.
Their class has constant occupancy along every walk. -/
theorem Walk.count (w : P.Walk G s x t y) (i : Bool) (L : Key V) :
    (P.group G s x i L ∩ t i).card = (P.group G s x i L ∩ s i).card := by
  induction w with
  | start => rfl
  | @more t u y z b w g eq e o old k used ih =>
    rw [← ih]
    by_cases a : i = b
    · subst i
      rw [e]
      let A := P.group G s x b L
      have match' : y ∈ A ↔ z ∈ A := by
        simp only [A,group,mem_filter,k]
        exact and_congr_left fun _ => iff_of_true (mem_holesAt.mpr ⟨_,w⟩)
          (mem_holesAt.mpr ⟨_,Walk.more w g eq e o old k used⟩)
      have ne : y ≠ z := fun h => w.gap.out _ (h.symm ▸ old)
      change (A ∩ (insert y (t b)).erase z).card = _
      by_cases hit : z ∈ A
      · have same : A ∩ (insert y (t b)).erase z = insert y ((A ∩ t b).erase z) := by
          have := match'.mpr hit
          ext v
          simp only [mem_inter,mem_insert,mem_erase]
          grind
        rw [same,card_insert_of_notMem,card_erase_add_one (mem_inter.mpr ⟨hit,old⟩)]
        exact fun h => w.gap.out _ (mem_inter.mp (mem_of_mem_erase h)).2
      have same : A ∩ (insert y (t b)).erase z = A ∩ t b := by
        have := mt match'.mp hit
        ext v
        simp only [mem_inter,mem_insert,mem_erase]
        grind
      rw [same]
    rw [Bool.eq_not_of_ne a,o]

#print axioms Walk.advance
#print axioms Walk.count
end ThreeEdges.Support.Policy
