import Reverse.Cores

/-! Eliminate transient ambiguities by one additional minimum over Best
splits, before considering a terminal component. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J D Q R E P : Finset V} {x y z : V} {X Y Z : Finset (Finset V)}

noncomputable def ambiguities (G : SimpleGraph V) (X : Finset (Finset V)) : ℕ := by
  classical
  exact (X.filter (Ambiguous G)).card

omit [DecidableRel G.Adj] in
theorem ambiguity (G : SimpleGraph V) (h : P ∉ Z) :
    ambiguities G (insert P Z) = ambiguities G Z + if @decide (Ambiguous G P)
      (Classical.propDecidable _) then 1 else 0 := by
  classical
  by_cases a : Ambiguous G P
  · simp [ambiguities,filter_insert,a,h]
  simp [ambiguities,filter_insert,a]

variable [Fintype V]

structure Stable (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop extends Best G D X where
  least : ∀ D' X', Best G D' X' → ambiguities G X ≤ ambiguities G X'

theorem Minimum.stable (g : Minimum G) : ∃ D X, Stable G D X := by
  classical
  obtain ⟨D,X,h⟩ := g.best
  let S := (univ : Finset (Finset V × Finset (Finset V))).filter
    (fun p => Best G p.1 p.2)
  have t : (D,X) ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨⟨A,Y⟩,a,b⟩ := exists_min_image S (fun p => ambiguities G p.2) ⟨_,t⟩
  exact ⟨A,Y,(mem_filter.mp a).2,fun D X h => b (D,X) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem Stable.stays (s : Stable G D X) (b : Best G J X) : Stable G J X :=
  ⟨b,s.least⟩

theorem Marked.node (a : Marked G J y X Q E Z) : Q.erase y ∈ X :=
  a.marks ▸ mem_insert_self ..

theorem Marked.can (a : Marked G J y X Q E Z) (ov : Overlap G) (f : G.CliqueFree 7) :
    (E ∩ core G Q).Nonempty := by
  have l := card_le_card (union_subset a.sub (core_sub G Q))
  rw [a.whole.six.card_eq] at l
  have := ov.core_count f a.whole.six
  have := a.many
  have := card_union_add_card_inter E (core G Q)
  exact card_pos.mp (by omega)

theorem Marked.core_move (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (ov : Overlap G) (hz : z ∈ E ∩ core G Q) :
    y ∈ core G Q ∧ Stable G (J.erase z) (insert (Q.erase z) Z) := by
  classical
  obtain ⟨ze,zc⟩ := mem_inter.mp hz
  have b := a.moves _ ze
  have t := s.least _ _ b
  have fn := a.whole.fresh (a.sub ze) a.others
  have fy := a.whole.fresh a.present a.others
  have no := (ov.unique a.whole.six (a.sub ze)).mpr zc
  rw [a.marks,ambiguity G fy,ambiguity G fn] at t
  simp only [no,decide_false,Bool.false_eq_true,↓reduceIte,add_zero] at t
  have cy : ¬ Ambiguous G (Q.erase y) := by
    intro p
    simp [p] at t
  refine ⟨(ov.unique a.whole.six a.present).mp cy,b,fun D Y m => ?_⟩
  have e := s.least _ _ m
  rw [a.marks,ambiguity G fy] at e
  rw [ambiguity G fn]
  simpa [no,cy] using e

theorem Marked.is_core (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (ov : Overlap G) (f : G.CliqueFree 7) : y ∈ core G Q := by
  obtain ⟨z,hz⟩ := a.can ov f
  exact (a.core_move s ov hz).1

theorem Best.detect (b : Best G D X) (g : Minimum G) (f : G.CliqueFree 7)
    (hy : y ∈ removable G Dᶜ 3) (c : G.IsNClique 6 Q) (yq : y ∈ Q)
    (p : P ∈ X) (t : Hit P Q) :
    ∃ R E Z, Marked G (insert y D) y X R E Z ∧ R.erase y = P := by
  have ov := g.overlap f
  have y0 := mem_compl.mp (mem_removable.mp hy).1
  have b' : Best G ((insert y D).erase y) X := by rwa [erase_insert y0]
  have hy' : y ∈ removable G ((insert y D).erase y)ᶜ 3 := by rwa [erase_insert y0]
  rcases b'.moves g f (mem_insert_self ..) hy' with ⟨E,o⟩|⟨R,E,Z,a⟩
  · have k := Node.seen ov (b.marks.nodes P p) c t yq y0
    have h : P ⊆ cut X := fun _ hv => mem_biUnion.mpr ⟨P,p,hv⟩
    have := k.trans (degIn_mono h y)
    have := o.miss
    omega
  refine ⟨R,E,Z,a,?_⟩
  obtain ⟨_,pc,K,k,u,_⟩ := b.marks.nodes P p
  have kr := ov.parts K Q R k c a.whole.six (fun d => t (d.mono_left u))
    (fun d => disjoint_left.mp d yq a.present)
  have h := ov K R k a.whole.six kr
  have l := card_le_card (union_subset u (inter_subset_left (s₂ := R)))
  rw [k.card_eq] at l
  have e := card_union_add_card_inter P (K ∩ R)
  rw [pc.card_eq] at e
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P ∩ (K ∩ R)).card by omega)
  obtain ⟨xp,xkr⟩ := mem_inter.mp hx
  have ne : x ≠ y := by rintro rfl; exact y0 ((b.marks.nodes _ p).1 xp)
  exact b.marks.nodes.uniqueAt (mem_erase.mpr ⟨ne,(mem_inter.mp xkr).2⟩) a.node p xp

end BK9.Reverse
