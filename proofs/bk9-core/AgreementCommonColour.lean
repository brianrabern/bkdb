import AgreementBudget

/-! For three high terminals that must agree, every other color
forces two distinct components whose only possible certificates are
the two colors under consideration. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Function Reopen.Door.Clear.Tri.Signed.Binary
variable {T B : Finset V}

def Limited (G : SimpleGraph V) [DecidableRel G.Adj] (R T D : Finset V)
    (c : V → ℕ) (a b : ℕ) := ∀ k < 4, Opens G R T D c k → k = a ∨ k = b

omit [Fintype V] in
theorem limited_of_bad {r : V → Fin 3} {i : Fin 3} {a b : ℕ}
    (bad : ¬ListCol G D (residual G R T (shift (Equiv.swap a b) c (turn r i)))) :
    Limited G R T D c a b := by
  intro k _ ok
  by_contra! no
  apply bad
  apply ok
  intro _ _ j _
  have fix : Equiv.swap a b k = k := Equiv.swap_apply_of_ne_of_ne no.1 no.2
  unfold shift
  split
  · exact ⟨fun e => (congrArg _ e).trans fix,
      fun e => (Equiv.swap a b).injective (e.trans fix.symm)⟩
  exact Iff.rfl

theorem Least.twoLimited (h : Least G S) (sub : R ⊆ S)
    (hx : HighAt G S x) (hy : HighAt G S y) (hz : HighAt G S z)
    (a : ForcedPair G R x y) (b : ForcedPair G R x z) (diff : y ≠ z)
    (hc : FourOn G R c) {q : ℕ} (bd : q < 4) (ne : q ≠ c x) :
    let U := R ∩ lowPart G 4 S
    ∃ D ∈ components G U, ∃ B ∈ components G U, D ≠ B ∧
      Limited G R U D c (c x) q ∧ Limited G R U B c (c x) q := by
  let U := R ∩ lowPart G 4 S
  let r := zone G x y
  let τ := Equiv.swap (c x) q
  have lo (i) (m : i ∈ U) : degIn G R i ≤ 4 :=
    (degIn_mono sub _).trans (mem_filter.mp (mem_inter.mp m).2).2.le
  have out {i} (m : i ∈ R) (g : HighAt G S i) : i ∈ R \ U :=
    mem_sdiff.mpr ⟨m,fun n => Finset.disjoint_left.mp h.parts.1
      (mem_inter.mp n).2 (mem_filter.mpr g)⟩
  have high {i} (m : i ∈ R \ U) : HighAt G S i := by
    obtain ⟨s,o⟩ := mem_sdiff.mp m
    have inc := sub s
    rw [← h.parts.2] at inc
    exact mem_filter.mp ((mem_union.mp inc).resolve_left (fun t => o (mem_inter.mpr ⟨s,t⟩)))
  have same {i j} (m : i ∈ R \ U) (n : j ∈ R \ U) (e : G.Adj i j)
      {v} (g : HighAt G S v) : Near G v i ↔ Near G v j :=
    ⟨across h.frame g (high m) (high n) e,across h.frame g (high n) (high m) e.symm⟩
  have safe : ∀ i ∈ R \ U, ∀ j ∈ R \ U, G.Adj i j → τ (c i) = c j → r i = r j := by
    intro i m j n e _
    simp only [r,zone,same m n e hx,same m n e hy]
  have far {i j} (g : ForcedPair G R i j) : ¬Near G i j := fun o => o.elim g.2.2.1
    (fun e => hc.valid _ g.1 _ g.2.1 e (g.2.2.2 _ hc))
  have yz : ForcedPair G R y z :=
    ⟨a.2.1,b.2.1,diff,fun _ g => (a.2.2.2 _ g).symm.trans (b.2.2.2 _ g)⟩
  have rx : r x = 0 := by simp [r,zone,Near]
  have ry : r y = 1 := by simp [r,zone,far a,show Near G y y from .inl rfl]
  have rz : r z = 2 := by simp [r,zone,far b,far yz]
  have inv : Involutive τ := by intro i; simp [τ]
  have cl : ∀ i ∈ range 4, τ i ∈ range 4 := by
    intro i k
    by_cases t : i = c x
    · rw [t,Equiv.swap_apply_left]; exact mem_range.mpr bd
    by_cases d : i = q
    · rw [d,Equiv.swap_apply_right]; exact mem_range.mpr (hc.bound _ a.1)
    rwa [Equiv.swap_apply_of_ne_of_ne t d]
  have move : τ (c x) ≠ c x := by rw [Equiv.swap_apply_left]; exact ne
  have reject (i) : ∃ A, District G R U A ∧
      ¬ListCol G A (residual G R U (shift τ c (turn r i))) := by
    have g := turnProper hc inv cl safe i
    have xy := a.2.2.2 _ hc
    have xz := b.2.2.2 _ hc
    fin_cases i
    · apply rejectTurn inter_subset_left lo (out a.1 hx) (out a.2.1 hy) a g
      simpa [shift,turn,rx,ry,← xy] using move
    · apply rejectTurn inter_subset_left lo (out a.1 hx) (out a.2.1 hy) a g
      simpa [shift,turn,rx,ry,← xy] using move.symm
    apply rejectTurn inter_subset_left lo (out b.1 hx) (out b.2.1 hz) b g
    simpa [shift,turn,rx,rz,← xz] using move.symm
  obtain ⟨D,p,d⟩ := reject 0
  obtain ⟨j,_,_,_,g⟩ := p.bridge hc inv cl d
  obtain ⟨i,m,n⟩ := (show ∃ i : Fin 3, i ≠ 0 ∧ i ≠ j by
    by_cases e : j = 1
    · exact ⟨2,by decide,by rw [e]; decide⟩
    exact ⟨1,by decide,Ne.symm e⟩)
  obtain ⟨B,l,k⟩ := reject i
  exact ⟨D,p.1,B,l.1,by rintro rfl; exact k (g i m n),limited_of_bad d,limited_of_bad k⟩

end BK9.V3.Agreement
