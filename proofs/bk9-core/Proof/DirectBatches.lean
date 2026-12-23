import DirectJoined

/-! # XIV §2. Charges for cross edges of two disjoint sets of prescriptions. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R K X Y : Finset V} {U W : Finset (Finset V)}

abbrev rows (U : Finset (Finset V)) := U.biUnion id

structure Batch (U : Finset (Finset V)) : Prop where
  pos : U.Nonempty
  cap : U.card ≤ 2
  two : ∀ X ∈ U, X.card = 2
  apart : ∀ X ∈ U, ∀ Y ∈ U, X ≠ Y → Disjoint X Y

def Meets (G : SimpleGraph V) (X Y : Finset V) := ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

def links (G : SimpleGraph V) (U W : Finset (Finset V)) (j : Bool) : SimpleGraph (Finset V) where
  Adj X Y := X ≠ Y ∧ ((X ∈ W ∧ Y ∈ W ∧ j = true) ∨
    (((X ∈ U ∧ Y ∈ W) ∨ (X ∈ W ∧ Y ∈ U)) ∧ Meets G X Y))
  symm := ⟨by
    rintro X Y ⟨n,h|⟨k,x,i,y,l,e⟩⟩
    · exact ⟨n.symm,.inl ⟨h.2.1,h.1,h.2.2⟩⟩
    exact ⟨n.symm,.inr ⟨k.symm.imp And.symm And.symm,y,l,x,i,e.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [DecidableRel G.Adj] in
theorem inside (i : X ∈ U) : X ⊆ rows U := fun _ k => mem_biUnion.mpr ⟨X,i,k⟩

omit [DecidableRel G.Adj] in
theorem Batch.separate (l : Batch U) (d : Disjoint (rows U) (rows W)) : Disjoint U W := by
  apply disjoint_left.mpr
  intro X i h
  obtain ⟨x,k⟩ := card_pos.mp (show 0 < X.card by rw [l.two _ i]; decide)
  exact disjoint_left.mp d (inside i k) (inside h k)

omit [DecidableRel G.Adj] in
theorem Batch.apart_union (l : Batch U) (r : Batch W) (d : Disjoint (rows U) (rows W)) :
    ∀ X ∈ U ∪ W, ∀ Y ∈ U ∪ W, X ≠ Y → Disjoint X Y := by
  intro X i Y k n
  rcases mem_union.mp i with a|a <;> rcases mem_union.mp k with b|b
  · exact l.apart _ a _ b n
  · exact d.mono (inside a) (inside b)
  · exact d.symm.mono (inside a) (inside b)
  · exact r.apart _ a _ b n

theorem cross_count (w : Batch W) (d : Disjoint R (rows W))
    {D : SimpleGraph (Finset V)} [DecidableRel D.Adj]
    (e : ∀ Y ∈ W, D.Adj X Y → Meets G X Y) :
    (nb G R X).card + degIn D W X ≤ (nb G (R ∪ rows W) X).card := by
  have count : degIn D W X ≤ (nb G (rows W) X).card := by
    apply disjoint_count (F := id) (fun _ i _ j n =>
      w.apart _ (mem_anchors.mp i).1 _ (mem_anchors.mp j).1 n)
    intro Y i
    obtain ⟨k,h⟩ := mem_anchors.mp i
    obtain ⟨x,l,y,p,edge⟩ := e _ k h
    exact ⟨y,p,mem_nb.mpr ⟨inside k p,x,l,edge⟩⟩
  have dj : Disjoint (nb G R X) (nb G (rows W) X) := d.mono
    (fun _ h => (mem_nb.mp h).1) (fun _ h => (mem_nb.mp h).1)
  apply (Nat.add_le_add_left count _).trans
  rw [← card_union_of_disjoint dj]
  exact card_le_card (union_subset (nb_mono subset_union_left) (nb_mono subset_union_right))

variable {j : Bool}
theorem Batch.budget [DecidableRel (links G U W j).Adj] (l : Batch U) (r : Batch W)
    (d : Disjoint (rows U) (rows W)) (dr : Disjoint R (rows U)) (ds : Disjoint R (rows W))
    (lc : ∀ X ∈ U, (nb G (R ∪ rows W) X).card ≤ 9)
    (rc : ∀ X ∈ W, (nb G (R ∪ rows U) X).card + j.toNat ≤ 9)
    (X) (i : X ∈ U ∪ W) : (nb G R X).card + degIn (links G U W j) (U ∪ W) X ≤ 9 := by
  let D := links G U W j
  have ab := l.separate d
  rw [degIn_union ab]
  rcases mem_union.mp i with h|h
  · have out := disjoint_left.mp ab h
    have zero : degIn D U X = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro Y k
      obtain ⟨u,_,t|⟨t,_⟩⟩ := mem_anchors.mp k
      · exact out t.1
      exact t.elim (fun p => disjoint_left.mp ab u p.2) (fun p => out p.1)
    rw [zero,zero_add]
    exact (cross_count (G := G) r ds (fun _ _ k =>
      (k.2.resolve_left (fun p => out p.1)).2)).trans (lc _ h)
  · have out := disjoint_right.mp ab h
    have low := cross_count (X := X) (G := G) (D := D) l dr (fun _ i k =>
      (k.2.resolve_left (fun p => disjoint_left.mp ab i p.2.1)).2)
    have one : degIn D W X ≤ j.toNat := by
      cases j with
      | false =>
        apply Nat.le_of_eq
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro Y k
        obtain ⟨u,_,t|⟨t,_⟩⟩ := mem_anchors.mp k
        · exact Bool.false_ne_true t.2.2
        exact t.elim (fun p => out p.1) (fun p => disjoint_right.mp ab u p.2)
      | true =>
        have e : anchors D W X ⊆ W.erase X := subset_erase.mpr
          ⟨filter_subset _ _,fun k => (mem_anchors.mp k).2.ne rfl⟩
        apply (card_le_card e).trans
        rw [card_erase_of_mem h]
        have := r.cap
        change _ ≤ 1
        omega
    rw [← add_assoc]
    exact (Nat.add_le_add low one).trans (rc _ h)

end BK9.V3.Direct
