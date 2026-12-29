import ChaseFive

/-! # A choice between two paths

Two reserved places at x,y can require distinct colours at x,y
and at least one of two more comparisons. The two paths are
y → x → v and x → y → u.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V T : Type} [DecidableEq V] {H : Finset V}
    {G : SimpleGraph V} [DecidableRel G.Adj]

structure Layout (G : SimpleGraph V) (H : Finset V) (T : Type) where
  tail : T × Bool → V × Bool
  inj : Function.Injective tail
  target : T × Bool → V
  fixed : Head V
  old : ∀ e, e ∉ Set.range tail → fixed e = e.1 ∨ G.Adj e.1 (fixed e)
  covers : ∀ x ∈ H, ∀ y ∈ H, G.Adj x y → ∃ e, e ∉ Set.range tail ∧
    ((e.1 = x ∧ fixed e = y) ∨ (e.1 = y ∧ fixed e = x))

namespace Layout
variable (L : Layout G H T)

noncomputable def run (k : T → Bool) (e : V × Bool) :=
  if h : ∃ p, L.tail p = e then
    let p := h.choose
    if p.2 = k p.1 then L.target p else (L.tail (p.1,!p.2)).1
  else L.fixed e

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem path (k : T → Bool) (j : T) (i : Bool) :
    L.run k (L.tail (j,i)) =
      if i = k j then L.target (j,i) else (L.tail (j,!i)).1 := by
  have h : ∃ p, L.tail p = L.tail (j,i) := ⟨_,rfl⟩
  rw [run,dite_eq_left h]
  simp [L.inj h.choose_spec]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem stays (k : T → Bool) (e) (h : e ∉ Set.range L.tail) : L.run k e = L.fixed e :=
  dite_eq_right h

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem change (k : T → Bool) (j : T) :
    ∃ l, Swing (L.run k) (L.run l) (L.tail (j,k j)) (L.tail (j,!k j)) := by
  classical
  let l := Function.update k j (!k j)
  refine ⟨l,by simp [path],by simp [path,l],?_⟩
  intro u a b
  by_cases m : u ∈ Set.range L.tail
  · obtain ⟨⟨r,i⟩,rfl⟩ := m
    have n : r ≠ j := by
      rintro rfl
      have e : i = k r ∨ i = !k r := by cases i <;> cases k r <;> decide
      rcases e with e|e
      · exact a (by rw [e])
      exact b (by rw [e])
    rw [path,path,show l r = k r from Function.update_of_ne n _ _]
  rw [stays _ _ _ m,stays _ _ _ m]

/- Each swing has only three ends. Some vertex of a five lies
outside all three and needs an edge that is not old. -/
theorem mobile (three : ∀ x ∈ H, degIn G H x ≤ 3) :
    Mobile (fun f => ∃ k, L.run k = f) H := by
  classical
  rintro _ ⟨k,rfl⟩ W sub five q
  have safe : ∃ x ∈ W, ∀ j, L.tail (j,!k j) = q → ∀ i,
      (L.tail (j,i)).1 ≠ x ∧ L.run k (L.tail (j,i)) ≠ x := by
    by_cases h : ∃ j, L.tail (j,!k j) = q
    · obtain ⟨j,h⟩ := h
      let B : Finset V := {(L.tail (j,k j)).1,q.1,L.target (j,k j)}
      have small : B.card ≤ 3 := (card_insert_le ..).trans
        (Nat.add_le_add_right (card_le_two) _)
      have ex : ∃ x ∈ W, x ∉ B := by
        by_contra! no
        have := (card_le_card (show W ⊆ B from no)).trans small
        rw [five.1] at this
        contradiction
      obtain ⟨x,a,n⟩ := ex
      refine ⟨x,a,fun l e i => ?_⟩
      have eq : l = j := congrArg Prod.fst (L.inj (e.trans h.symm))
      subst l
      have ca : (L.tail (j,k j)).1 ≠ x := fun d => n (d ▸ mem_insert_self ..)
      have cb : q.1 ≠ x := fun d => n (d ▸ mem_insert_of_mem (mem_insert_self ..))
      have cc : L.target (j,k j) ≠ x := fun d => n (d ▸ mem_insert_of_mem
        (mem_insert_of_mem (mem_singleton_self _)))
      rcases (show i = k j ∨ i = (!k j) by cases i <;> cases k j <;> decide) with rfl|rfl
      · rw [path,ite_eq_left rfl]
        exact ⟨ca,cc⟩
      rw [path,ite_eq_right (by simp),Bool.not_not,h]
      exact ⟨cb,ca⟩
    obtain ⟨x,a⟩ := card_pos.mp (show 0 < W.card by rw [five.1]; decide)
    exact ⟨x,a,fun j e => (h ⟨j,e⟩).elim⟩
  obtain ⟨x,a,miss⟩ := safe
  have ex : ∃ y ∈ W, x ≠ y ∧ ¬G.Adj x y := by
    by_contra! no
    have inc : W.erase x ⊆ anchors G H x := fun y h => mem_anchors.mpr
      ⟨sub (mem_erase.mp h).2,no y (mem_erase.mp h).2 (mem_erase.mp h).1.symm⟩
    have b := (card_le_card inc).trans (three _ (sub a))
    rw [card_erase_of_mem a,five.1] at b
    contradiction
  obtain ⟨y,b,n,notOld⟩ := ex
  have used : ∃ e, e.1 ∈ W ∧ e ∈ Set.range L.tail ∧ (e.1 = x ∨ L.run k e = x) := by
    rcases (five.2 _ a _ b n).2 with ⟨i,d⟩|⟨i,d⟩
    · refine ⟨(x,i),a,?_,Or.inl rfl⟩
      by_contra no
      rw [L.stays _ _ no] at d
      exact notOld (d ▸ ((L.old _ no).resolve_left (fun h => n (h.symm.trans d))))
    refine ⟨(y,i),b,?_,Or.inr d⟩
    by_contra no
    rw [L.stays _ _ no] at d
    exact notOld (d ▸ ((L.old _ no).resolve_left (fun h => n (d.symm.trans h))).symm)
  obtain ⟨_,m,⟨⟨j,i⟩,rfl⟩,link⟩ := used
  obtain ⟨l,d⟩ := L.change k j
  refine ⟨_,_,_,?_,fun e => link.elim (miss j e i).1 (miss j e i).2,⟨l,rfl⟩,d⟩
  by_cases eq : i = k j
  · subst i; exact m
  have same : (!i) = k j := by cases i <;> cases h : k j <;> simp_all
  have v := (five.inside m).1
  rwa [path,ite_eq_right eq,same] at v

theorem satisfy [Fintype V] (three : ∀ x ∈ H, degIn G H x ≤ 3) :
    ∃ c : V → ℕ, (∀ x ∈ H, c x < 4) ∧
      (∀ x ∈ H, ∀ y ∈ H, G.Adj x y → c x ≠ c y) ∧
      ∀ j, ∃ i, ∀ z ∈ H, (L.tail (j,i)).1 ∈ H → z ≠ (L.tail (j,i)).1 →
        z = (L.tail (j,!i)).1 ∨ z = L.target (j,i) → c z ≠ c (L.tail (j,i)).1 := by
  classical
  obtain ⟨_,⟨k,rfl⟩,c,b,p⟩ := colour ⟨_,fun _ => false,rfl⟩ (L.mobile three)
  have step (e : V × Bool) (a : e.1 ∈ H) (u : L.run k e ∈ H) (n : e.1 ≠ L.run k e) :
      c e.1 ≠ c (L.run k e) := p _ a _ u ⟨n,.inl ⟨e.2,rfl⟩⟩
  refine ⟨c,b,?_,fun j => ⟨k j,?_⟩⟩
  · intro x a y u e
    obtain ⟨l,h,⟨s,t⟩|⟨s,t⟩⟩ := L.covers x a y u e
    · have m := step l
      rw [L.stays _ _ h,s,t] at m
      exact m a u e.ne
    have m := step l
    rw [L.stays _ _ h,s,t] at m
    exact (m u a e.ne.symm).symm
  intro z hz a n h
  rcases h with rfl|rfl
  · have m := step (L.tail (j,!k j))
    simp only [path,Bool.not_eq_self,Bool.not_not,ite_false] at m
    exact m hz a n
  have m := step (L.tail (j,k j))
  rw [path,ite_eq_left rfl] at m
  exact (m a hz n.symm).symm

end Layout
end ThreeEdges.Slots
