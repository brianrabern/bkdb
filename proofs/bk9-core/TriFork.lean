import TriBlank

/-! Two distinct exits, even with a prescribed first slide. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v : V}


variable {f : V → C}

def Single (G : SimpleGraph V) (Q : Finset V) (y : V) :=
  ∀ i ∈ Q, ∀ j ∈ Q, G.Adj i y → G.Adj j y → i = j

/-- A single entry can avoid any specified single exit, even if
the other contacts are repeated. -/
theorem avoid (bad : ¬G.Colorable 4) (T : Triple G Q) (c : Cap G)
    (h : Hole G f x) (out : x ∉ Q) (m : u ∈ Q) (e : G.Adj x u)
    (sx : Single G Q x) (sy : Single G Q y) :
    ∃ z, ExitTo G Q f x u z ∧ z ≠ y := by
  by_contra! only
  have step := lowSlide bad h (T.low c ⟨out,u,m,e.symm⟩) e
  let g := update f x (f u)
  have a : Hole G g u := step.slide h
  have outside (z) (s : Once G g u z) (n : z ∉ Q) (d : z ≠ x) : z = y :=
    only z ⟨step,n,d,.inl s⟩
  have pivot (j) (l : j ∈ Q) (s : Once G g u j) : G.Adj j y := by
    by_contra no
    have stop (z) (b : Once G (update g u (g j)) j z) : z ∈ Q.erase j := by
      refine mem_erase.mpr ⟨b.1.ne.symm,?_⟩
      by_contra n
      have d : z ≠ x := by
        rintro rfl
        exact s.1.ne (sx u m j l e.symm b.1)
      exact no (only z ⟨step,n,d,.inr ⟨j,l,s,b⟩⟩ ▸ b.1)
    have two : #(Q.erase j) = 2 := by rw [card_erase_of_mem l,T.size]
    have := (jam bad (s.slide a) (T.high _ l) _ (by omega) stop).2.1
    omega
  by_cases adj : G.Adj u y
  · have stop (z) (b : Once G g u z) : z ∈ ({x,y} : Finset V) := by
      by_cases n : z ∈ Q
      · exact (b.1.ne (sy u m z n adj (pivot z n b))).elim
      by_cases d : z = x
      · exact mem_insert.mpr (.inl d)
      exact mem_insert_of_mem (mem_singleton.mpr (outside z b n d))
    have small : #({x,y} : Finset V) ≤ 2 := (card_insert_le ..).trans (by simp)
    have := (jam bad a (T.high _ m) _ (by omega) stop).2.1
    omega
  have stop (z) (b : Once G g u z) : z ∈ insert x (Q.erase u) := by
    by_cases n : z ∈ Q
    · exact mem_insert_of_mem (mem_erase.mpr ⟨b.1.ne.symm,n⟩)
    by_cases d : z = x
    · exact mem_insert.mpr (.inl d)
    exact (adj (outside z b n d ▸ b.1)).elim
  have two : #(Q.erase u) = 2 := by rw [card_erase_of_mem m,T.size]
  have all := (jam bad a (T.high _ m) _ ((card_insert_le ..).trans (by omega)) stop).2.2.1
  have both (i) (k : i ∈ Q.erase u) : G.Adj i y :=
    pivot i (mem_erase.mp k).2 (all _ (mem_insert_of_mem k))
  have small : #(Q.erase u) ≤ 1 := card_le_one.mpr fun i l j r =>
    sy i (mem_erase.mp l).2 j (mem_erase.mp r).2 (both _ l) (both _ r)
  omega

theorem twoExits (bad : ¬G.Colorable 4) (T : Triple G Q) (c : Cap G)
    (h : Hole G f x) (out : x ∉ Q) (m : u ∈ Q) (e : G.Adj x u)
    (single : ∀ v, Touch G Q v → Single G Q v) :
    ∃ y z, y ≠ z ∧ ExitTo G Q f x u y ∧ ExitTo G Q f x u z := by
  have sx := single x ⟨out,u,m,e.symm⟩
  obtain ⟨y,b,_⟩ := avoid bad T c h out m e sx sx
  obtain ⟨z,d,ne⟩ := avoid bad T c h out m e sx (single y (b.run h out m).1)
  exact ⟨y,z,ne.symm,b,d⟩

end Reopen.Door.Clear.Tri
