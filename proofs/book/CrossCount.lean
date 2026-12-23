import CrossSeed

/-! # When both fours are recorded, count their completions -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}


def Enough (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r s : Sides V) (b : Bool) (x : V) :=
  let F := P.frame G r (P.splitSix G r)
  ∃ R ⊆ F.members x (s (!b)), F.test G s b x R ∧ (F.members x (s b)).card ≤ R.card

theorem enough_of_partners (m : Reverse.Minimum G) (br : P.Best G r) (cs : P.With G r s)
    (rx : Release G (s b) x) (bare : Bare G x y) (ys : y ∈ s b)
    (a : Face G (s b) R) (xr : x ∈ R)
    (same : ∀ w, Completes G R w → (∀ i, P.key G r i w = P.key G r i x) →
      P.tag G r w = P.tag G r x)
    (sub : ∀ v ∈ s b, P.tag G r v = P.tag G r x → v ∈ D)
    (bound : D.card ≤ (carrier G R \ R).card) : P.Enough G r s b x := by
  have hit {v} (hv : v ∈ carrier G R \ R) :=
    (mem_carrier.mp (mem_sdiff.mp hv).1).resolve_left (mem_sdiff.mp hv).2
  have keep {v} (hv : v ∈ carrier G R \ R) := cross_swap m br cs rx bare ys a xr (hit hv)
  have inc : carrier G R \ R ⊆ anchors G (s (!b)) x :=
    fun _ h => opposite_mem cs.1 a xr (hit h)
  refine ⟨carrier G R \ R,?_,⟨inc,fun _ h =>
    ⟨cross_free m cs.1 rx a xr (hit h),(keep h).2⟩⟩,?_⟩
  · intro v h
    have vs := (mem_anchors.mp (inc h)).1
    exact mem_filter.mpr ⟨vs,same v (hit h) (same_visit br cs rx.1 vs (keep h))⟩
  exact (card_le_card (fun _ h => sub _ (mem_filter.mp h).1 (mem_filter.mp h).2)).trans bound

theorem paired_count (m : Reverse.Minimum G) (cs : Complete G s)
    (rx : Release G (s b) x)
    (a : Face G (s b) R) (xr : x ∈ R) (big : Large G x) :
    let Q := anchors G (s (!b)) x
    (carrier G Q \ Q).card ≤ (carrier G R \ R).card := by
  intro Q
  obtain ⟨w,wr⟩ := a.extendsTo
  have q := rx.face m cs
  have wq := opposite_mem cs a xr wr
  have cx : Completes G Q x := fun _ hv => (mem_anchors.mp hv).2
  have dis := (cs b).1.disj.mono a.sub q.sub
  obtain ⟨inside,many⟩ := large_pair m big a.four q.four dis xr wq cx wr
  have sub : carrier G Q \ Q ⊆ R := by
    intro v hv
    obtain ⟨h,out⟩ := mem_sdiff.mp hv
    have c := (mem_carrier.mp h).resolve_left out
    have inc := inside _ (q.four.insert c) (.inr (mem_insert_of_mem wq))
    exact (mem_union.mp (inc (mem_insert_self ..))).resolve_right out
  by_cases few : (carrier G Q \ Q).card ≤ 3
  · exact few.trans many
  have eq := eq_of_subset_of_card_le sub (by rw [a.four.card_eq]; omega)
  have all : Q ⊆ carrier G R \ R := by
    intro v hv
    refine mem_sdiff.mpr ⟨mem_carrier.mpr (.inr ?_),Finset.disjoint_right.mp dis hv⟩
    intro u hu
    obtain ⟨h,out⟩ := mem_sdiff.mp (eq.ge hu)
    exact (((mem_carrier.mp h).resolve_left out) v hv).symm
  rw [eq,a.four.card_eq,← q.four.card_eq]
  exact card_le_card all

private theorem count (m : Reverse.Minimum G) (cs : Complete G s)
    (rx : Release G (s b) x) (ry : Release G (s b) y) (bare : Bare G x y)
    (a : Face G (s b) R) (xr : x ∈ R) (mark : required G s b (carrier G R)) :
    let Q := anchors G (s (!b)) x
    (carrier G Q \ Q).card ≤ (carrier G R \ R).card := by
  intro Q
  obtain ⟨w,wr⟩ := a.extendsTo
  by_cases big : Large G x
  · exact paired_count m cs rx a xr big
  have one : carrier G Q \ Q ⊆ {x} := by
    intro v hv
    obtain ⟨h,out⟩ := mem_sdiff.mp hv
    exact mem_singleton.mpr (single m cs rx ry bare a xr mark big
      ((mem_carrier.mp h).resolve_left out))
  have pos := card_pos.mpr (show (carrier G R \ R).Nonempty from
    ⟨w,mem_sdiff.mpr ⟨mem_carrier.mpr (.inr wr),wr.outside⟩⟩)
  exact (card_le_card one).trans (by rw [card_singleton]; exact pos)

theorem both (m : Reverse.Minimum G) (br : P.Best G r) (cs : P.With G r s)
    (eq : P = required G s)
    (rx : Release G (s b) x) (ry : Release G (s b) y) (bare : Bare G x y)
    (a : Face G (s b) R) (xr : x ∈ R) (mark : P b (carrier G R))
    (other : P (!b) (carrier G (anchors G (s (!b)) x))) : P.Enough G r s b x := by
  let Q := anchors G (s (!b)) x
  have q := rx.face m cs.1
  have cx : Completes G Q x := fun _ hv => (mem_anchors.mp hv).2
  have kr : carrier G R ∈ P.key G r b x := mem_key.mpr
    ⟨cs.transfer ⟨br.1,rfl⟩ ⟨mark,R,a,rfl⟩,contained G _ xr⟩
  have kq : carrier G Q ∈ P.key G r (!b) x := mem_key.mpr
    ⟨cs.transfer ⟨br.1,rfl⟩ ⟨other,Q,q,rfl⟩,mem_carrier.mpr (.inr cx)⟩
  have no (v) (e : ∀ i, P.key G r i v = P.key G r i x) : ¬ P.Player G r v := by
    intro p
    have l := mem_key.mp (show carrier G R ∈ P.key G r b v from (e b).ge kr)
    have h := mem_key.mp (show carrier G Q ∈ P.key G r (!b) v from (e _).ge kq)
    have n := p.only br ⟨br.1,rfl⟩ l.1 l.2
    have t := p.only br ⟨br.1,rfl⟩ h.1 h.2
    have := (Prod.mk.inj (Option.some.inj (n.symm.trans t))).1
    cases b <;> contradiction
  have nx := no x (fun _ => rfl)
  refine enough_of_partners m br cs rx bare ry.1 a xr
    (fun v _ e => (ordinary nx).mpr ⟨no v e,e⟩) ?_
    (count m cs.1 rx ry bare a xr (eq ▸ mark))
  intro v hv e
  have k := ((ordinary nx).mp e).2 (!b)
  exact mem_sdiff.mpr ⟨(mem_key.mp (k.ge kq)).2,
    fun h => Finset.disjoint_left.mp (cs.1 b).1.disj hv (q.sub h)⟩

#print axioms both
end ThreeEdges.Support.Policy
