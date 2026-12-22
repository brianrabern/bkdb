import DirectContacts

/-! # XIV §4. Chaining restorations without changing the prescribed colours. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B R H U : Finset V}
    {q y s v a u : V} {f : Frame G A q y} {c h : V → ℕ}

def Step (G : SimpleGraph V) (R : Finset V) (c : V → ℕ) (H : Finset V) :=
  ∃ d, (∀ x ∈ R, d x = c x) ∧ Good G d H

omit [DecidableEq V] in
theorem Step.follow (p : Step G R c H) (le : R ⊆ H)
    (more : ∀ d, (∀ x ∈ R, d x = c x) → Good G d H → Step G H d U) : Step G R c U := by
  obtain ⟨d,k,g⟩ := p
  obtain ⟨e,b,t⟩ := more d k g
  exact ⟨e,fun _ i => (b _ (le i)).trans (k _ i),t⟩

def Armed (f : Frame G A q y) (R : Finset V) (c : V → ℕ) :=
  ∀ H h, R ⊆ H → (∀ x ∈ R, h x = c x) → Good G h H → Disjoint f.T H → y ∈ H →
    Extends G h H f.block

theorem Armed.next (k : Armed f R c) (sub : R ⊆ H) (old : ∀ x ∈ R, h x = c x) :
    Armed f H h := fun _ _ j agree => k _ _ (sub.trans j)
      (fun _ i => (agree _ (sub i)).trans (old _ i))

variable [Fintype V] [DecidableRel G.Adj]

theorem Saved.arm (m : Minimum G) (g : Saved G R c s v a u)
    (hs : s ∈ A) (hv : v ∈ f.B) (ha : a ∈ f.E q) (hu : u ∈ A ∪ f.B) :
    ∃ X ⊆ ({u} : Finset V), Good G c (R ∪ {s,v,a} ∪ X) ∧ Armed f (R ∪ {s,v,a} ∪ X) c := by
  obtain ⟨X,xu,good,eq,w,i,k⟩ := g.use
  refine ⟨X,xu,good,?_⟩
  intro H d sub old hc dis yi
  have ws : w ∈ A ∪ f.B := (mem_insert.mp i).elim
    (fun e => mem_union_left _ (e.symm ▸ hs)) (fun j => mem_singleton.mp (xu j) ▸ hu)
  have wr : w ∈ R ∪ {s,v,a} ∪ X := (mem_insert.mp i).elim
    (fun e => by rw [e]; simp) (mem_union_right _)
  rw [f.split,Extends,union_insert,insert_eq_of_mem (mem_union_left _ yi)]
  exact f.finish_repeat m hc dis hs hv (sub (by simp)) (sub (by simp))
    (by rw [old s (by simp),old v (by simp),eq]) ha (sub (by simp)) ws (sub wr)
    (by rw [old a (by simp),old _ wr,k])

theorem two_cross (m : Minimum G) (hs : s ∈ A) (hv : v ∈ f.B)
    (ha : a ∈ A) (hu : u ∈ f.B) (ne : v ≠ u) (sub : ({s,v,a,u} : Finset V) ⊆ R)
    (e : c s = c v) (k : c a = c u) : Armed f R c := by
  intro H d le old hc dis yi
  have sv (x) (i : x ∈ A) (y) (j : y ∈ f.B) : x ≠ y :=
    fun e => disjoint_left.mp f.separate i (e.symm ▸ j)
  obtain ⟨b,stay,good⟩ := f.centre.wings m hc dis
  have same (x) (i : x ∈ R) := (stay _ (le i)).trans (old _ i)
  have hit (x) (i : x ∈ f.T) (z) (j : z ∈ A ∪ f.B) := f.centre.full x i z j
  rw [f.split,Extends,union_insert,insert_eq_of_mem (mem_union_left _ yi)]
  obtain ⟨w,keep,ok⟩ := extend_pairs (p := s) (q := v) (r := a) (s := u) m good
    (disjoint_union_right.mpr ⟨dis,f.apart⟩)
    (mem_union_left _ (le (sub (by simp)))) (mem_union_left _ (le (sub (by simp))))
    (mem_union_left _ (le (sub (by simp)))) (mem_union_left _ (le (sub (by simp))))
    (sv _ hs _ hv) (sv _ hs _ hu) (sv _ ha _ hv) (sv _ ha _ hu) ne
    (by rw [same s (sub (by simp)),same v (sub (by simp)),e])
    (by rw [same a (sub (by simp)),same u (sub (by simp)),k])
    (fun _ i => ⟨hit _ i _ (mem_union_right _ hv),hit _ i _ (mem_union_right _ hu),
      hit _ i _ (mem_union_left _ hs),hit _ i _ (mem_union_left _ ha)⟩)
  rw [union_assoc] at ok
  exact ⟨_,fun _ i => (keep _ (mem_union_left _ i)).trans (stay _ i),ok⟩

theorem greedy_set (m : Minimum G) (hc : Good G c R) (dis : Disjoint H R)
    (n : 2 ≤ H.card) (hit : ∀ x ∈ U, ∀ v ∈ H, G.Adj x v) : Extends G c R U :=
  restore m hc (fun x i _ => ⟨H,n,disjoint_union_right.mpr ⟨dis,disjoint_left.mpr
    (fun _ j k => (hit _ k _ j).ne rfl)⟩,hit x i⟩)

theorem finish_all (m : Minimum G) (hc : Good G c R) (win : Armed f R c)
    (dis : Disjoint f.T R) (yi : y ∈ R) (all : f.base ⊆ R) : False := by
  obtain ⟨_,_,h⟩ := win R c (Subset.refl _) (fun _ _ => rfl) hc dis yi
  exact no_good m.childMinimal (h.mono (by
    intro x i
    by_cases j : x ∈ f.block
    · exact mem_union_right _ j
    · exact mem_union_left _ (all (mem_sdiff.mpr ⟨i,j⟩))))

end BK9.V3.Direct
