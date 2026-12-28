import TriLoad

/-! Choose a menu of allowed colorings for each triangle. Only the
signed load of that triangle can change when we choose another entry. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

abbrev Menu (V : Type) := Finset V → Finset (V → ℕ)

def Fits (G : SimpleGraph V) [DecidableRel G.Adj] (M : Menu V) (f : V → ℕ) :=
  ∀ Q, Triple G Q → ∃ g ∈ M Q, ∀ x ∈ Q, f x = g x

structure Menus (G : SimpleGraph V) [DecidableRel G.Adj] (M : Menu V) : Prop where
  cover : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q
  avail : ∀ Q, Triple G Q → (M Q).Nonempty
  legal : ∀ Q, Triple G Q → ∀ g ∈ M Q, (∀ x ∈ Q, g x < 4) ∧ Set.InjOn g ↑Q

variable {M : Menu V} {f g : V → ℕ}

theorem Menus.start (P : Menus G M) : ∃ f, Fits G M f := by
  have pick (Q : Finset V) : ∃ g, Triple G Q → g ∈ M Q := by
    by_cases t : Triple G Q
    · obtain ⟨g,m⟩ := P.avail Q t
      exact ⟨g,fun _ => m⟩
    exact ⟨fun _ => 0,fun h => (t h).elim⟩
  choose g hg using pick
  have chooseQ (x : V) : ∃ Q, G.degree x = 5 → x ∈ Q ∧ Triple G Q := by
    by_cases d : G.degree x = 5
    · obtain ⟨Q,a⟩ := P.cover _ d
      exact ⟨Q,fun _ => a⟩
    exact ⟨∅,fun e => (d e).elim⟩
  choose q hq using chooseQ
  refine ⟨fun x => g (q x) x,fun Q T => ⟨g Q,hg _ T,?_⟩⟩
  intro x m
  obtain ⟨a,b⟩ := hq x (T.high x m)
  dsimp only
  rw [b.same T a m]

omit [DecidableEq V] in
theorem Menus.paint (P : Menus G M) (F : Fits G M f) : Paint G f := by
  constructor
  · intro x m
    obtain ⟨Q,mx,T⟩ := P.cover _ (mem_filter.mp m).2
    obtain ⟨g,l,h⟩ := F _ T
    rw [h _ mx]
    exact (P.legal _ T _ l).1 x mx
  intro x m y n e
  obtain ⟨Q,mx,T⟩ := P.cover _ (mem_filter.mp m).2
  have my := T.closed _ mx _ (mem_filter.mp n).2 e
  obtain ⟨g,l,h⟩ := F _ T
  rw [h _ mx,h _ my]
  exact fun d => e.ne ((P.legal _ T _ l).2 mx my d)

def switch (Q : Finset V) (f g : V → ℕ) (x : V) := if x ∈ Q then g x else f x

theorem Fits.change (F : Fits G M f) (T : Triple G Q) (m : g ∈ M Q) :
    Fits G M (switch Q f g) := by
  intro R H
  by_cases d : Q = R
  · subst R; exact ⟨g,m,fun _ l => ite_eq_left l⟩
  obtain ⟨w,l,p⟩ := F _ H
  exact ⟨w,l,fun x a => (ite_eq_right (fun b => d (T.same H b a))).trans (p _ a)⟩

abbrev Weights (V : Type) := Finset V → V → ℤ

noncomputable def signal (G : SimpleGraph V) [DecidableRel G.Adj] (W : Weights V)
    (U Q : Finset V) (g : V → ℕ) := fun c : Fin 4 => total Q (load G U (W U)) g c.val

def flat (G : SimpleGraph V) [DecidableRel G.Adj] (W : Weights V) (U : Finset V) (f : V → ℕ) :=
  level (highs G) (load G U (W U)) (∑ x ∈ U, W U x) f

variable {W : Weights V}

theorem addSignal (T : Triple G Q) (W : Weights V) (U : Finset V)
    (f g : V → ℕ) (c : Fin 4) :
    total (highs G) (load G U (W U)) (switch Q f g) c.val =
    total (highs G \ Q) (load G U (W U)) f c.val + signal G W U Q g c := by
  have sub : Q ⊆ highs G := fun x m => mem_filter.mpr ⟨mem_univ _,T.high x m⟩
  unfold signal total
  rw [← sum_sdiff sub]
  congr 1
  · apply sum_congr rfl
    intro x m
    simp [switch,(mem_sdiff.mp m).2]
  apply sum_congr rfl
  intro x m
  simp [switch,m]

theorem sameSignal (T : Triple G Q) (h : signal G W U Q g = signal G W U Q f)
    (ok : ¬flat G W U f) : ¬flat G W U (switch Q f g) := by
  intro b
  apply ok
  intro c hc
  let t : Fin 4 := ⟨c,hc⟩
  have eq := addSignal T W U f g t
  have e := addSignal T W U f f t
  have l : switch Q f f = f := by ext; simp [switch]
  rw [l] at e
  rw [h,← e] at eq
  exact eq.symm.trans (b c hc)


theorem uniqueSignal (T : Triple G Q) {p : V → ℕ}
    (a : flat G W U (switch Q f g)) (b : flat G W U (switch Q f p)) :
    signal G W U Q g = signal G W U Q p := by
  ext c
  apply add_left_cancel (a := total (highs G \ Q) (load G U (W U)) f c.val)
  rw [← addSignal T,← addSignal T,a _ c.isLt,b _ c.isLt]

omit [DecidableEq V] in
theorem current (F : Fits G M f) (T : Triple G Q) (W : Weights V) (U : Finset V) :
    ∃ g ∈ M Q, signal G W U Q g = signal G W U Q f := by
  obtain ⟨g,l,e⟩ := F _ T
  refine ⟨g,l,?_⟩
  ext c
  unfold signal total
  apply sum_congr rfl
  intro x m
  rw [e x m]

def varies (G : SimpleGraph V) [DecidableRel G.Adj] (M : Menu V) (W : Weights V)
    (Q U : Finset V) := ∃ g ∈ M Q, ∃ h ∈ M Q, signal G W U Q g ≠ signal G W U Q h

noncomputable def affected (G : SimpleGraph V) [DecidableRel G.Adj] (M : Menu V) (W : Weights V)
    (Q : Finset V) (S : Finset (Finset V)) := S.filter (varies G M W Q)

noncomputable def price (G : SimpleGraph V) [DecidableRel G.Adj] (M : Menu V) (W : Weights V)
    (Q U : Finset V) :=
  (M Q).sup fun g => #((M Q).filter fun h => signal G W U Q h = signal G W U Q g)

theorem expense (T : Triple G Q) (M : Menu V) (W : Weights V) (f : V → ℕ) (U : Finset V) :
    #((M Q).filter fun g => flat G W U (switch Q f g)) ≤ price G M W Q U := by
  let X := (M Q).filter fun g => flat G W U (switch Q f g)
  change #X ≤ _
  rcases X.eq_empty_or_nonempty with h|⟨g,m⟩
  · simp [h]
  have sub : X ⊆ (M Q).filter (fun h => signal G W U Q h = signal G W U Q g) := by
    intro p l
    exact mem_filter.mpr ⟨(mem_filter.mp l).1,uniqueSignal T (mem_filter.mp l).2 (mem_filter.mp m).2⟩
  exact (card_le_card sub).trans (le_sup (f := fun g =>
    #((M Q).filter fun h => signal G W U Q h = signal G W U Q g)) (mem_filter.mp m).1)

end Reopen.Door.Clear.Tri.Signed
