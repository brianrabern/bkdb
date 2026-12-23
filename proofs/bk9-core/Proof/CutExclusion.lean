import CutContraction
import TriangleReduction

/-! # Four-edge cuts at a clique with a high and three lows -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B T : Finset V} {z x p q : V}

/-- In a critical graph a low cannot meet two members of a low triangle
that is complete to a vertex of degree five. -/
theorem CriticalOn.low_triangle_exclusion (h : CriticalOn G S)
    (size : T.card = 3) (low : T ⊆ lowPart G 4 S) (cl : CliqueOn G T)
    (hx : x ∈ S) (high : degIn G S x = 5) (complete : ∀ u ∈ T, G.Adj x u)
    (hz : z ∈ S) (lz : degIn G S z = 4) (out : z ∉ T)
    (hp : p ∈ T) (hq : q ∈ T) (ne : p ≠ q) (ep : G.Adj z p) (eq : G.Adj z q) :
    False := by
  have common (u) (hu : u ∈ T) : G.Adj z u := by
    by_cases up : u = p
    · exact up.symm ▸ ep
    by_cases uq : u = q
    · exact uq.symm ▸ eq
    exact h.low_gallai.no_diamond (low hp) (low hq) (mem_filter.mpr ⟨hz,lz⟩) (low hu)
      (cl _ hp _ hq ne) ep.symm eq.symm (cl _ hp _ hu (Ne.symm up)) (cl _ hq _ hu (Ne.symm uq))
      (fun e => out (e.symm ▸ hu))
  have xz : x ≠ z := by
    intro e
    rw [e,lz] at high
    contradiction
  by_cases edge : G.Adj x z
  · have xout : x ∉ T := fun hx => (complete _ hx).ne rfl
    have all : CliqueOn G (insert x (insert z T)) := by
      apply extend_clique (extend_clique cl common)
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact edge
      · exact complete _ hv
    have five : (insert x (insert z T)).card = 5 := by
      rw [card_insert_of_notMem (by simp [xz,xout]), card_insert_of_notMem out, size]
    exact h.no_high_five
      (insert_subset hx (insert_subset hz (low.trans (filter_subset ..)))) five all
      (mem_insert_self ..) high.ge
  · classical
    have d : LowTriangle G S T x z :=
      ⟨size,low,cl,hx,hz,xz,edge,complete,common⟩
    have := (d.degrees h high.le (by omega)).2.1
    omega

/-- The exterior four consists of a low triangle T and the high vertex x.
The monochromatic shore A cannot touch two distinct members of T. -/
theorem MonoCut.exclude (m : MonoCut G S A B z) (h : CriticalOn G S)
    (sub : T ⊆ B) (size : T.card = 3) (low : T ⊆ lowPart G 4 S) (cl : CliqueOn G T)
    (hx : x ∈ B) (high : degIn G S x = 5) (complete : ∀ u ∈ T, G.Adj x u)
    (hp : p ∈ T) (hq : q ∈ T) (ne : p ≠ q)
    (ep : ∃ u ∈ A, G.Adj u p) (eq : ∃ v ∈ A, G.Adj v q) : False := by
  classical
  apply (m.critical h).low_triangle_exclusion size _ _ (mem_insert_of_mem hx)
    ((m.preserved h hx).trans high) _ (mem_insert_self ..) (m.degree h) (fun hz => m.out (sub hz))
    hp hq ne ((m.link (sub hp)).mpr ep) ((m.link (sub hq)).mpr eq)
  · intro u hu
    exact mem_filter.mpr ⟨mem_insert_of_mem (sub hu),
      (m.preserved h (sub hu)).trans (mem_filter.mp (low hu)).2⟩
  · intro u hu v hv diff
    exact (foldGraph.interior m.right m.out (sub hu) (sub hv)).mpr (cl _ hu _ hv diff)
  · intro u hu
    exact (foldGraph.interior m.right m.out hx (sub hu)).mpr (complete _ hu)

theorem CriticalOn.cut_exclusion (h : CriticalOn G S)
    (cov : S = A ∪ B) (dis : Disjoint A B) (four : crossing G A B = 4) (mono : MonoEnds G A B)
    (sub : T ⊆ B) (size : T.card = 3) (low : T ⊆ lowPart G 4 S) (cl : CliqueOn G T)
    (hx : x ∈ B) (high : degIn G S x = 5) (complete : ∀ u ∈ T, G.Adj x u)
    (hp : p ∈ T) (hq : q ∈ T) (ne : p ≠ q)
    (ep : ∃ u ∈ A, G.Adj u p) (eq : ∃ v ∈ A, G.Adj v q) : False := by
  obtain ⟨z,m⟩ := mono.choose four cov dis
  exact m.exclude h sub size low cl hx high complete hp hq ne ep eq

end BK9.V3
