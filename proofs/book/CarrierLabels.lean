import EightPlaces
import Labels

/-! # The six carrier laws for the endgame -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V I : Type} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Policy V}
    {r s t : Sides V} {b : Bool} {x y w : V} {D Q : Finset V}

/-- The own-side four is unrecorded. Its opposite recorded four
must contain the singleton, hence is the release support by rigidity. -/
theorem singleton (m : Reverse.Minimum G) (a : P.Backed G s) (cs : P.With G r s)
    (mob : P.mobile G s b x) (rx : Release G (s b) x)
    (five : G.IsNClique 5 Q) (hx : x ∈ Q) (one : (Q ∩ s (!b)).card = 1) :
    (carrier G (anchors G (s (!b)) x) \ Q).card ≤ 3 := by
  obtain ⟨u,eq⟩ := card_eq_one.mp one
  have um := mem_inter.mp (show u ∈ Q ∩ s (!b) by simp [eq])
  have xu : x ≠ u := fun e => Finset.disjoint_left.mp (cs.1 b).1.disj rx.1 (e.symm ▸ um.2)
  have ur := mem_anchors.mpr (show u ∈ s (!b) ∧ G.Adj x u from ⟨um.2,five.isClique hx um.1 xu⟩)
  have sub : Q.erase u ⊆ s b := by
    intro v hv
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    exact ((cs.1 b).2 v).resolve_right fun h => ne (mem_singleton.mp
      (eq ▸ (mem_inter.mpr (show v ∈ Q ∧ v ∈ s (!b) from ⟨hv,h⟩))))
  have ext : Completes G (Q.erase u) u :=
    fun _ z => five.isClique um.1 (mem_erase.mp z).2 (mem_erase.mp z).1.symm
  have face : Face G (s b) (Q.erase u) := ⟨sub,five.erase_of_mem um.1,u,ext⟩
  have no : ¬ P b (carrier G (Q.erase u)) :=
    fun d => mob.1 _ face d (mem_erase.mpr ⟨xu,hx⟩)
  obtain ⟨E,h,cover⟩ := a.cover cs.1 sub face.four (contained G _) no
  have hit : u ∈ E ∩ s (!b) := (mem_union.mp (cover ▸
    mem_union_left E (mem_carrier.mpr (.inr ext)) : u ∈ Q.erase u ∪ (E ∩ s (!b)))).resolve_left
      (notMem_erase _ _)
  obtain ⟨f,e⟩ := h.occupants (cs.1 b).1.right
  have same := rigid m.degree_le (cs.1 b).1 rx f.sub f.four
    (not_disjoint_iff.mpr ⟨u,hit,ur⟩)
  rw [same] at e cover
  have inc : E \ Q ⊆ (anchors G (s (!b)) x).erase u := by
    intro v hv
    obtain ⟨ve,out⟩ := mem_sdiff.mp hv
    have both := mem_union_right (carrier G (Q.erase u)) ve
    rw [cover] at both
    exact mem_erase.mpr ⟨fun z => out (z.symm ▸ um.1),
      (mem_union.mp both).resolve_left fun h => out (mem_of_mem_erase h)⟩
  rw [e]
  exact (card_le_card inc).trans (by rw [card_erase_of_mem ur,(rx.face m cs.1).four.card_eq])

noncomputable def label (P : Policy V) (G : SimpleGraph V) (r : Sides V) (x : V) :=
  ((P.name G r x).map Prod.snd).getD ∅

theorem label_eq (m : Reverse.Minimum G) (br : P.Best G r) (cs : P.With G r s)
    (mob : P.mobile G s b x) (rx : Release G (s b) x) :
    P.label G r x = carrier G (anchors G (s (!b)) x) := by
  rw [label,read_name m br cs mob rx]
  rfl

/-- Further restrictions, including balancing and holds, do not
change the dictionary. The names do not depend on the holds. -/
theorem labels (m : Reverse.Minimum G) (br : P.Best G r) (a : P.Backed G r) {F : System V I}
    (family : ∀ s, F.allowed s → P.With G r s)
    (tag : ∀ s, F.allowed s → ∀ b x, F.free s b x → Release G (s b) x → P.mobile G s b x)
    (K : Holds V) (b : Bool) : F.Labels G K b (P.label G r) := by
  have eq {s x} (c : F.current K s) (f : F.free s b x) (h : Release G (s b) x) :=
    label_eq m br (family s c.1) (tag s c.1 b x f h) h
  have present {s y} (c : F.current K s) (py : F.Potential G K b y) :
      P.has G s (!b) (P.label G r y) := by
    obtain ⟨t,ct,f,h⟩ := py
    rw [eq ct f h]
    exact (family t ct.1).transfer (family s c.1)
      (recorded m (family t ct.1) (tag t ct.1 b y f h) h).1
  constructor
  · rintro x ⟨s,c,f,h⟩
    rw [eq c f h]
    exact mem_carrier.mpr (.inr fun _ hv => (mem_anchors.mp hv).2)
  · rintro x ⟨s,c,f,h⟩
    rw [eq c f h]
    exact (recorded m (family s c.1) (tag s c.1 b x f h) h).2
  · intro x _ s c f h
    rw [eq c f h]
    exact contained ..
  · intro x px t ct
    exact ((present ct px).occupants ((family _ ct.1).1 _).1.left).1.four.card_eq.ge
  · intro x y _ py ne s c f h
    obtain ⟨g,hg⟩ := (present c py).occupants ((family _ c.1).1 _).1.left
    apply Finset.disjoint_left.mpr
    intro v hv hy
    have touch := not_disjoint_iff.mpr ⟨v,mem_inter.mpr ⟨hy,(mem_anchors.mp hv).1⟩,hv⟩
    have same := rigid m.degree_le ((family _ c.1).1 b).1 h g.sub g.four touch
    rw [same] at hg
    exact ne ((eq c f h).trans hg)
  · intro s c x f h Q five hx one
    rw [eq c f h]
    exact singleton m (a.transfer br (family _ c.1)) (family _ c.1) (tag s c.1 b x f h) h five hx one

#print axioms singleton
#print axioms labels
end ThreeEdges.Support.Policy
