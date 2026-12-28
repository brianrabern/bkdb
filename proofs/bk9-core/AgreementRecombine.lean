import AgreementDiagonal

/-! The diagonal of blocked assignments is blocked whenever its
lists have the correct sizes. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed Function
namespace Column
variable {B : Finset V} {w : V → ℤ} {F : ℕ → V → Finset ℕ}

omit [Fintype V] in
theorem partSize (p : SplitAt G D A B z) (cn : ConnOn G D) (a : Balanced G w A)
    (s : ∀ k, Stuck G D (F k)) (eq : ∀ i ∈ D, #(diag F i) = degIn G D i) :
    ∀ i ∈ A, #(diag (part G A z F) i) = degIn G A i := by
  have other (i) (m : i ∈ A) (d : i ≠ z) :
      #(diag (part G A z F) i) = degIn G A i := by
    rw [partAway d,away p m d,eq _ (p.sub m)]
  intro i m
  by_cases d : i = z
  · subst i
    exact sized a _ (fun k => (s k).side p cn) z m other
  exact other i m d

omit [Fintype V] in
theorem recombine (t : Balanced G w D) (s : ∀ k, Stuck G D (F k))
    (eq : ∀ i ∈ D, #(diag F i) = degIn G D i) :
    ¬ ListCol G D (diag F) := by
  induction t generalizing F with
  | point x =>
    rintro ⟨f,m,_⟩
    have n := (mem_filter.mp (m x (mem_singleton_self _))).2
    have b : Binary.Bad G {x} (F (f x)) := ⟨(s _).room,(s _).no⟩
    rw [b.empty] at n
    exact notMem_empty _ n
  | @block U ne two _ =>
    obtain ⟨v,m⟩ := ne
    have same (i) (n : i ∈ U) (k) : F k i = F k v := by
      obtain ⟨_,u⟩ := lists_equal two ⟨v,m⟩ (s k).room (s k).no
      exact (u i n).1.trans (u v m).1.symm
    have lists (i) (n : i ∈ U) : diag F i = diag F v := by
      ext k
      simp only [diag,mem_filter,same i n]
    have sz : #(diag F v) = #(F 0 v) := (eq v m).trans ((s 0).value v two.1 m).symm
    let bij : ↥(diag F v) ≃ ↥(F 0 v) := Fintype.equivOfCardEq (by simpa using sz)
    rintro ⟨f,l,ok⟩
    have mem (i) (n : i ∈ U) : f i ∈ diag F v := by rw [← lists i n]; exact l i n
    let g (i : V) := if h : i ∈ U then (bij ⟨f i,mem i h⟩).val else 0
    apply (s 0).no
    refine ⟨g,fun i n => ?_,fun i n j p e d => ?_⟩
    · rw [same i n]
      simp only [g,dite_eq_left n]
      exact (bij _).property
    simp only [g,dite_eq_left n,dite_eq_left p] at d
    exact ok i n j p e (congrArg Subtype.val (bij.injective (Subtype.ext d)))
  | @cut U A B z p a b l r =>
    have cn := (Balanced.cut p a b).conn
    rintro ⟨f,m,g⟩
    have hit := m z (p.sub p.mem)
    rw [diagUnion p s] at hit
    rcases mem_union.mp hit with h|h
    · apply l (F := part G A z F) (fun k => (s k).side p cn) (partSize p cn a s eq)
      refine ⟨f,fun i n => ?_,fun _ u _ v => g _ (p.sub u) _ (p.sub v)⟩
      by_cases d : i = z
      · subst i; exact h
      rw [partAway d]
      exact m i (p.sub n)
    · apply r (F := part G B z F) (fun k => (s k).side p.rev cn) (partSize p.rev cn b s eq)
      refine ⟨f,fun i n => ?_,fun _ u _ v => g _ (p.rev.sub u) _ (p.rev.sub v)⟩
      by_cases d : i = z
      · subst i; exact h
      rw [partAway d]
      exact m i (p.rev.sub n)
end Column
end BK9.V3.Agreement
