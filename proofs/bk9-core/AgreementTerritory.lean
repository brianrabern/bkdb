import AgreementDistrict

/-! Under three independent turns, two separated components carry
a tree on the three parts. Only contacts moved by the involution count. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest Function
open Reopen.Door.Clear.Tri.Signed.Binary
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R T D U : Finset V} {x y z : V} {c : V → ℕ} {τ : ℕ → ℕ} {r : V → Fin 3}

def turn (r : V → Fin 3) (i : Fin 3) (v : V) : Bool := decide (r v = i)

def Meets (G : SimpleGraph V) [DecidableRel G.Adj] (R T D : Finset V) (c τ' : V → ℕ)
    (r : V → Fin 3) (i : Fin 3) :=
  ∃ u ∈ R \ T, r u = i ∧ τ' u ≠ c u ∧ 0 < degIn G D u

def Spans (G : SimpleGraph V) [DecidableRel G.Adj] (R T D U : Finset V)
    (c : V → ℕ) (τ : ℕ → ℕ) (r : V → Fin 3) :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    Meets G R T D c (τ ∘ c) r i ∧ Meets G R T D c (τ ∘ c) r j ∧
    Meets G R T U c (τ ∘ c) r k ∧ (Meets G R T U c (τ ∘ c) r i ∨ Meets G R T U c (τ ∘ c) r j)

omit [Fintype V] [DecidableRel G.Adj] in
theorem turnProper (hc : FourOn G R c) (inv : Involutive τ)
    (cl : ∀ i ∈ range 4, τ i ∈ range 4)
    (safe : ∀ u ∈ R \ T, ∀ v ∈ R \ T, G.Adj u v → τ (c u) = c v → r u = r v)
    (i : Fin 3) : FourOn G (R \ T) (shift τ c (turn r i)) := by
  constructor
  · intro u m
    have k := hc.bound u (mem_sdiff.mp m).1
    unfold shift
    split
    · exact mem_range.mp (cl _ (mem_range.mpr k))
    exact k
  intro u m v n e
  have d := hc.valid u (mem_sdiff.mp m).1 v (mem_sdiff.mp n).1 e
  simp only [shift,turn,decide_eq_true_eq]
  split <;> split
  · exact inv.injective.ne d
  · intro eq
    have := safe _ m _ n e eq
    grind
  · intro eq
    have := safe _ n _ m e.symm eq.symm
    grind
  exact d

theorem District.bridge (p : District G R T D) (hc : FourOn G R c)
    (inv : Involutive τ) (cl : ∀ i ∈ range 4, τ i ∈ range 4) {i : Fin 3}
    (bad : ¬ListCol G D (residual G R T (shift τ c (turn r i)))) :
    ∃ j, i ≠ j ∧ Meets G R T D c (τ ∘ c) r i ∧ Meets G R T D c (τ ∘ c) r j ∧
      ∀ k, k ≠ i → k ≠ j → ListCol G D (residual G R T (shift τ c (turn r k))) := by
  obtain ⟨u,v,a,b,d,l,h,g⟩ := p.guard hc inv cl bad
  have hit {w} (m : touches D (anchors G (R \ T)) w) (n : τ (c w) ≠ c w) :
      Meets G R T D c (τ ∘ c) r (r w) := by
    obtain ⟨s,k,t⟩ := m
    obtain ⟨f,e⟩ := mem_anchors.mp t
    exact ⟨w,f,rfl,n,degIn_pos_iff.mpr ⟨s,k,e.symm⟩⟩
  by_cases e : r u = i
  · have f : r v ≠ i := fun t => d (by simp [turn,e,t])
    refine ⟨r v,f.symm,e ▸ hit a l,hit b h,fun k o q => g _ ?_⟩
    simp [turn,e,o.symm,q.symm]
  have f : r v = i := by by_contra o; exact d (by simp [turn,e,o])
  refine ⟨r u,Ne.symm e,f ▸ hit b h,hit a l,fun k o q => g _ ?_⟩
  simp [turn,f,o.symm,q.symm]

theorem twoDistricts
    (hc : FourOn G R c) (inv : Involutive τ) (cl : ∀ i ∈ range 4, τ i ∈ range 4)
    (reject : ∀ i, ∃ D, District G R T D ∧ ¬ListCol G D (residual G R T (shift τ c (turn r i)))) :
    ∃ D U, District G R T D ∧ District G R T U ∧ Apart G R D U ∧
      (∀ i ∈ D, degIn G R i = 4) ∧ (∀ i ∈ U, degIn G R i = 4) ∧ Spans G R T D U c τ r := by
  obtain ⟨D,p,b⟩ := reject 0
  obtain ⟨j,d,l,h,g⟩ := p.bridge hc inv cl b
  obtain ⟨k,a,t⟩ := (show ∃ k : Fin 3, k ≠ 0 ∧ k ≠ j by
    by_cases h1 : j = 1
    · exact ⟨2,by decide,by rw [h1]; decide⟩
    exact ⟨1,by decide,Ne.symm h1⟩)
  obtain ⟨U,q,f⟩ := reject k
  have ne : D ≠ U := by rintro rfl; exact f (g k a t)
  obtain ⟨v,e,m,n,_⟩ := q.bridge hc inv cl f
  have alt : v = 0 ∨ v = j := by omega
  refine ⟨D,U,p,q,p.apart q ne,p.2.full b,q.2.full f,0,j,k,d,a.symm,t.symm,l,h,m,?_⟩
  rcases alt with rfl|rfl
  · exact .inl n
  exact .inr n

theorem territories (sub : T ⊆ R) (lo : ∀ i ∈ T, degIn G R i ≤ 4)
    (mx : x ∈ R \ T) (my : y ∈ R \ T) (mz : z ∈ R \ T)
    (a : ForcedPair G R x y) (b : ForcedPair G R x z)
    (hc : FourOn G R c) (inv : Involutive τ) (cl : ∀ i ∈ range 4, τ i ∈ range 4)
    (move : τ (c x) ≠ c x) (rx : r x = 0) (ry : r y = 1) (rz : r z = 2)
    (safe : ∀ u ∈ R \ T, ∀ v ∈ R \ T, G.Adj u v → τ (c u) = c v → r u = r v) :
    ∃ D U, District G R T D ∧ District G R T U ∧ Apart G R D U ∧
      (∀ i ∈ D, degIn G R i = 4) ∧ (∀ i ∈ U, degIn G R i = 4) ∧ Spans G R T D U c τ r := by
  apply twoDistricts hc inv cl
  intro i
  have g := turnProper hc inv cl safe i
  have xy := a.2.2.2 _ hc
  have xz := b.2.2.2 _ hc
  fin_cases i
  · apply rejectTurn sub lo mx my a g
    simpa [shift,turn,rx,ry,← xy] using move
  · apply rejectTurn sub lo mx my a g
    simpa [shift,turn,rx,ry,← xy] using move.symm
  apply rejectTurn sub lo mx mz b g
  simpa [shift,turn,rx,rz,← xz] using move.symm

end BK9.V3.Agreement
