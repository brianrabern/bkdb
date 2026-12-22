import Partition.Permanent

/-! # A353 v2 V §4. The three forbidden labels after a transfer -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A K Q R : Finset V} {i j t z : V}
  {F L : Book V} {p q : Position V}

/-- One of the three labels consisting of the two wing rows and two central rows. -/
def Occurs (F : Book V) (A K : Finset V) : Prop :=
  ∃ i t z, t ∈ A ∩ K ∧ F i = some (A.erase t,z)

omit [Fintype V] [DecidableRel G.Adj] in
theorem Triangle.seat (a : Triangle G A K) (k : SixAt G p.right j K)
    (well : Well G p.H p.right) (dis : Disjoint p.B p.H)
    (sub : A.erase t ⊆ p.B) : t ∈ p.H := by
  obtain ⟨Q,z,mem,eq⟩ := k.data
  have lab := well.label _ _ _ mem
  have inc : Q ⊆ K := (occupants Q).trans eq.le
  have size := card_sdiff_add_card_inter K A
  rw [inter_comm,a.three,a.six.card_eq] at size
  obtain ⟨u,uq,notOut⟩ := exists_mem_notMem_of_card_lt_card
    (show (K \ A).card < Q.card by rw [lab.four.card_eq]; omega)
  have ua : u ∈ A := by
    by_contra miss
    exact notOut (mem_sdiff.mpr ⟨inc uq,miss⟩)
  have ut : u = t := by
    by_contra diff
    exact disjoint_left.mp dis (sub (mem_erase.mpr ⟨diff,ua⟩)) (lab.sub uq)
  exact ut ▸ lab.sub uq

theorem Triangle.record (a : Triangle G A K) (m : Reverse.Minimum G)
    (ht : t ∈ A ∩ K) (g : Good G p) (mem : p.left i = some (A.erase t,z)) :
    z = t := a.only_completion m ht (g.left.label _ _ _ mem).record

theorem Triangle.has_seat (a : Triangle G A K) (k : SixAt G p.right j K)
    (g : Good G p) (mem : p.left i = some (A.erase t,z)) : t ∈ p.H :=
  a.seat k g.right g.primary.disj (g.left.label _ _ _ mem).sub

omit [Fintype V] [DecidableRel G.Adj] in
theorem revised_source {x y : V} (mem : revise F x y i = some (Q,z)) :
    F i = some (Q,z) ∨
    ∃ U v, F i = some (U,v) ∧ y ∈ U ∧ Q = (insert x U).erase y ∧ z = y := by
  obtain ⟨⟨U,v⟩,old,eq⟩ := Option.map_eq_some_iff.mp mem
  simp only at eq
  split at eq <;> cases eq
  · exact .inr ⟨_,_,old,by assumption,rfl,rfl⟩
  exact .inl old

theorem Local.from_record (step : Local G p q) (h : Good G p) (mem : q.left i = some (Q,z)) :
    p.left i = some (Q,z) ∨ z ∉ q.H := by
  cases step with
  | release x y hole old =>
    rcases revised_source mem with prior | ⟨_,_,_,_,_,eq⟩
    · exact .inl prior
    right
    subst z
    exact by
      change y ∉ p.H
      exact disjoint_left.mp h.primary.disj old
  | _ => exact .inl mem

omit [Fintype V] in
theorem Local.other_book (step : Local G p q) : q.right = p.right := by
  cases step <;> rfl

theorem Preliminary.from_record (step : Preliminary G p q) (h : Good G p)
    (mem : q.left i = some (Q,z)) : p.left i = some (Q,z) ∨ z ∉ q.H := by
  obtain ⟨r,act,_,same,_,ext,_⟩ := step
  rw [← same]
  rcases ext.fresh _ _ _ mem with old | req
  · rcases act with left | right
    · exact left.from_record h old
    have eq : r.left = p.left := right.other_book
    exact .inl (eq ▸ old)
  exact .inr req.1.2

theorem Preliminary.backward (step : Preliminary G p q) (m : Reverse.Minimum G)
    (h : Good G p) (g : Good G q) (a : Triangle G A K)
    (k : SixAt G q.right j K) (present : Occurs q.left A K) : Occurs p.left A K := by
  obtain ⟨i,t,z,ht,mem⟩ := present
  have seat := a.has_seat k g mem
  have eq := a.record m ht g mem
  exact ⟨i,t,z,ht,(step.from_record h mem).resolve_right (fun out => out (eq.symm ▸ seat))⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Install.prior {x : V} (r : Install F R x j L) (mem : L i = some (Q,z)) :
    F i = some (Q,z) ∨ (Q = R ∧ z = x) := by
  cases r with
  | old => exact .inl mem
  | fresh =>
    by_cases eq : i = j
    · subst i
      rw [Function.update_self] at mem
      cases mem
      exact .inr ⟨rfl,rfl⟩
    exact .inl ((Function.update_of_ne eq _ _).symm.trans mem)

theorem Triangle.only (a : Triangle G A K) (m : Reverse.Minimum G) (ht : t ∈ A ∩ K) :
    Sole G (A.erase t) t :=
  ⟨fun _ hv => a.five.isClique (mem_inter.mp ht).1 (mem_erase.mp hv).2
    (mem_erase.mp hv).1.symm,fun _ hit => a.only_completion m ht hit⟩

theorem Triangle.not_double (a : Triangle G A K) (m : Reverse.Minimum G)
    (ht : t ∈ A ∩ K) {x y : V} (diff : x ≠ y)
    (hit : Completes G Q x) (other : Completes G Q y) : A.erase t ≠ Q := by
  rintro rfl
  exact diff ((a.only_completion m ht hit).trans (a.only_completion m ht other).symm)

end BK9.V3.Partition
