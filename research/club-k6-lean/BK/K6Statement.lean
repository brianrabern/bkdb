/-
The target statements, in core Lean 4 (no Mathlib), for finite graphs on `Fin n`.
Statements only: nothing here is proved except two sanity lemmas.  The Mathlib form belongs in Konigsberg.
-/
namespace BK

/-- A finite simple graph on the vertex set `Fin n`. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ x y, adj x y → adj y x
  irrefl : ∀ x, ¬ adj x x

/-- Every vertex has at most `d` neighbours. -/
def Graph.MaxDegLE {n : Nat} (G : Graph n) (d : Nat) : Prop :=
  ∀ v, ∃ l : List (Fin n), l.length ≤ d ∧ ∀ w, G.adj v w → w ∈ l

/-- `G` has a proper colouring with `k` colours. -/
def Graph.Colourable {n : Nat} (G : Graph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ∀ x y, G.adj x y → c x ≠ c y

/-- `G` contains a clique on `k` vertices. -/
def Graph.HasClique {n : Nat} (G : Graph n) (k : Nat) : Prop :=
  ∃ l : List (Fin n), l.length = k ∧ l.Nodup ∧ ∀ x, x ∈ l → ∀ y, y ∈ l → x ≠ y → G.adj x y

/-- **Target of the K6 programme (milestone M2).**  A graph with maximum degree at most 9 that is not
8-colourable contains a K6.  (For maximum degree at most 8 this is Brooks' theorem; the content is
chromatic number = maximum degree = 9.)  NOT PROVED. -/
def K6Statement : Prop :=
  ∀ (n : Nat) (G : Graph n), G.MaxDegLE 9 → ¬ G.Colourable 8 → G.HasClique 6

/-- **Borodin–Kostochka at Δ = 9.**  NOT PROVED; no route is known. -/
def BK9Statement : Prop :=
  ∀ (n : Nat) (G : Graph n), G.MaxDegLE 9 → ¬ G.Colourable 8 → G.HasClique 9

/-- A clique contains smaller cliques. -/
theorem Graph.HasClique.mono {n : Nat} {G : Graph n} {k j : Nat} (h : G.HasClique k) (hj : j ≤ k) :
    G.HasClique j := by
  obtain ⟨l, hlen, hnd, hadj⟩ := h
  refine ⟨l.take j, ?_, ?_, ?_⟩
  · rw [List.length_take, hlen]; exact Nat.min_eq_left hj
  · exact hnd.sublist (List.take_sublist j l)
  · intro x hx y hy hxy
    exact hadj x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy) hxy

/-- Sanity: the conjecture at Δ = 9 implies the K6 statement. -/
theorem k6_of_bk9 (h : BK9Statement) : K6Statement :=
  fun n G hd hc => (h n G hd hc).mono (by decide)

end BK
