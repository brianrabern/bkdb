import Direct
import Partition.WingRows

/-!
# Reading a label from a four

The carrier of a four consists of the four and all its common neighbours.
It remembers its occupants on every five-clique-free side on which it
is represented. In particular the represented carriers form an antichain.
-/

namespace ThreeEdges.Support
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y Q R D : Finset V} {x w : V}

noncomputable def carrier (G : SimpleGraph V) (Q : Finset V) : Finset V := by
  classical
  exact univ.filter fun v => v ∈ Q ∨ Completes G Q v

omit [DecidableRel G.Adj] in
@[simp] theorem mem_carrier : x ∈ carrier G Q ↔ x ∈ Q ∨ Completes G Q x := by
  classical
  simp [carrier]

omit [DecidableRel G.Adj] in
theorem contained (G : SimpleGraph V) (Q : Finset V) : Q ⊆ carrier G Q :=
  fun _ h => mem_carrier.mpr (.inl h)

structure Face (G : SimpleGraph V) (Y Q : Finset V) : Prop where
  sub : Q ⊆ Y
  four : G.IsNClique 4 Q
  extendsTo : ∃ v, Completes G Q v

namespace Face
variable (f : Face G Y Q)
include f

omit [DecidableRel G.Adj] in
theorem read (free : Free G Y) : carrier G Q ∩ Y = Q := by
  ext v
  constructor
  · intro hv
    obtain ⟨h,hy⟩ := mem_inter.mp hv
    exact (mem_carrier.mp h).resolve_right fun c =>
      free _ (insert_subset hy f.sub) (f.four.insert c)
  exact fun h => mem_inter.mpr ⟨contained G Q h,f.sub h⟩

omit [DecidableRel G.Adj] in
theorem antichain (free : Free G Y) (r : Face G Y R)
    (le : carrier G Q ⊆ carrier G R) : Q = R := by
  have sub := inter_subset_inter le (Subset.rfl : Y ⊆ Y)
  rw [f.read free,r.read free] at sub
  exact eq_of_subset_of_card_le sub (by rw [f.four.card_eq,r.four.card_eq])

omit [DecidableRel G.Adj] in
theorem sees (hx : x ∈ Q) (hw : w ∈ carrier G Q) (ne : w ≠ x) : G.Adj x w := by
  rcases mem_carrier.mp hw with h | h
  · exact f.four.isClique hx h ne.symm
  exact (h x hx).symm

theorem size (m : Reverse.Minimum G) : 5 ≤ (carrier G Q).card ∧ (carrier G Q).card ≤ 8 := by
  obtain ⟨v,c⟩ := f.extendsTo
  constructor
  · have le := card_le_card (insert_subset (mem_carrier.mpr (.inr c)) (contained G Q))
    rwa [card_insert_of_notMem c.outside,f.four.card_eq] at le
  exact BK9.F.Parts.small m (contained G Q) (by rw [f.four.card_eq]; decide)
    (fun _ h _ k => f.sees h k)

omit [Fintype V] [DecidableRel G.Adj] in
theorem replace (c : Completes G Q x) (hw : w ∈ Q) :
    Face G (insert x (Y.erase w)) ((insert x Q).erase w) := by
  have q := f.four.insert c
  have m : w ∈ insert x Q := mem_insert_of_mem hw
  refine ⟨?_,q.erase_of_mem m,w,fun _ h => q.isClique m (mem_erase.mp h).2 (mem_erase.mp h).1.symm⟩
  rw [← erase_insert_of_ne (c w hw).ne]
  exact erase_subset_erase _ (insert_subset_insert _ f.sub)

omit [DecidableRel G.Adj] in
theorem shrink (c : Completes G Q x) (p : Permitted G (insert x Q) w) :
    carrier G ((insert x Q).erase w) ⊆ carrier G Q := by
  intro z hz
  have mem := p.shrink (x := x) (f.four.insert c) (mem_carrier.mp hz)
  rw [erase_insert c.outside] at mem
  exact mem_carrier.mpr mem

end Face

variable {s : Sides V} {b : Bool}

/-- The support of a release is automatically a face. -/
theorem Release.face (m : Reverse.Minimum G) (h : Complete G s) (rx : Release G (s b) x) :
    Face G (s (!b)) (anchors G (s (!b)) x) :=
  ⟨filter_subset ..,((h b).1.opposite (m.degree_le x) rx.1 rx.2).2.1,
    x,fun _ hv => (mem_anchors.mp hv).2⟩

/-- If x is private to one release, any carrier representing it
on the opposite side is forced by its four neighbours. -/
theorem Release.identify (m : Reverse.Minimum G) (h : Complete G s) (rx : Release G (s b) x)
    (r : Face G (s (!b)) R) (mem : x ∈ carrier G R) :
    R = anchors G (s (!b)) x := by
  have c := (mem_carrier.mp mem).resolve_left (fun hx =>
    Finset.disjoint_left.mp (h b).1.disj rx.1 (r.sub hx))
  exact eq_of_subset_of_card_le (fun v hv => mem_anchors.mpr ⟨r.sub hv,c v hv⟩)
    (by rw [r.four.card_eq,(rx.face m h).four.card_eq])

#print axioms Face.size
end ThreeEdges.Support
