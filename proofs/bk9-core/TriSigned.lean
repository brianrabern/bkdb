import TriSix

/-! A sufficient condition in terms of signed incidence counts alone.
There is no restriction on repeated contacts with a high triangle. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

def uneven (G : SimpleGraph V) [DecidableRel G.Adj] (W : Weights V) (Q U : Finset V) :=
  ∃ x ∈ Q, ∃ y ∈ Q, load G U (W U) x ≠ load G U (W U) y

noncomputable def zeros (G : SimpleGraph V) [DecidableRel G.Adj] (W : Weights V) :=
  (pieces G).filter fun U => (∑ x ∈ U, W U x) = 0

def Removable (G : SimpleGraph V) [DecidableRel G.Adj] (W : Weights V)
    (Q : Finset V) (S : Finset (Finset V)) :=
  (S.filter (uneven G W Q)).Nonempty ∧
  (∑ U ∈ S.filter (uneven G W Q), tariff Q (load G U (W U))) < 6

theorem permutationTest (cap : Cap G) (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (W : Weights V) (bal : ∀ U ∈ pieces G, Balanced G (W U) U)
    (peel : ∀ S ⊆ zeros G W, S.Nonempty → ∃ Q, Triple G Q ∧ Removable G W Q S) :
    G.Colorable 4 := by
  apply spareColor cap (fullMenu cov) W (fun _ T _ a => (shape T.size a).1) bal
  intro S sub ne
  obtain ⟨Q,T,m,k⟩ := peel S sub ne
  have e : S.filter (uneven G W Q) = affected G six W Q S :=
    filter_congr fun _ _ => (active_iff T.size).symm
  rw [e] at m k
  refine ⟨Q,T,m,?_⟩
  rw [sixSize T.size]
  exact (sum_le_sum fun _ l => feeBound T.size (mem_filter.mp l).2).trans_lt k

/-- If every nonempty subfamily sees a triangle that is uneven
on just one or two of its members, the load sizes need no further check. -/
theorem twoPieces (cap : Cap G) (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (W : Weights V) (bal : ∀ U ∈ pieces G, Balanced G (W U) U)
    (peel : ∀ S ⊆ zeros G W, S.Nonempty → ∃ Q, Triple G Q ∧
      (S.filter (uneven G W Q)).Nonempty ∧ #(S.filter (uneven G W Q)) ≤ 2) :
    G.Colorable 4 := by
  apply permutationTest cap cov W bal
  intro S sub ne
  obtain ⟨Q,T,m,k⟩ := peel S sub ne
  refine ⟨Q,T,m,?_⟩
  have a (U : Finset V) : tariff Q (load G U (W U)) ≤ 2 := by unfold tariff; split <;> decide
  apply lt_of_le_of_lt (sum_le_sum (fun U _ => a U))
  rw [sum_const,smul_eq_mul]
  omega

omit [DecidableRel G.Adj] in
/-- A sufficient test checks every two-connected subset of size at least two. For a forest this is just alternation on edges. -/
theorem weightOfBlocks (conn : ConnOn G U) (ne : U.Nonempty)
    (blocks : ∀ B ⊆ U, TwoConnOn G B → 2 ≤ #B → (∑ x ∈ B, w x) = 0) :
    Balanced G w U := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases s : #U = 1
    · obtain ⟨x,rfl⟩ := card_eq_one.mp s
      exact .point x
    by_cases t : TwoConnOn G U
    · exact .block ne t (blocks _ (Subset.refl _) t (by have := card_pos.mpr ne; omega))
    have ex : ¬∀ v ∈ U, ConnOn G (U.erase v) := fun a => t ⟨conn,a⟩
    unfold ConnOn at ex
    push Not at ex
    obtain ⟨v,m,x,a,y,b,d⟩ := ex
    have p := cutAt (G := G) m a
    have l : insert v (region G (U.erase v) x) ⊂ U := by
      refine ⟨p.sub,fun k => d (inRegion.mp ?_)⟩
      exact (mem_insert.mp (k (mem_erase.mp b).2)).resolve_left (mem_erase.mp b).1
    have r : U \ region G (U.erase v) x ⊂ U :=
      ⟨p.rev.sub,fun k => (mem_sdiff.mp (k (mem_erase.mp a).2)).2 (inRegion.mpr .refl)⟩
    exact .cut p (ih _ l (p.conn conn) ⟨_,p.mem⟩ (fun _ h => blocks _ (h.trans l.1)))
      (ih _ r (p.rev.conn conn) ⟨_,p.rev.mem⟩ (fun _ h => blocks _ (h.trans r.1)))

end Reopen.Door.Clear.Tri.Signed
