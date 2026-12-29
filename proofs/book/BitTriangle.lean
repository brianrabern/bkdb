import BitRequests

/-! # Turning one bit in a triangle

Minimise the number of tests still open after choosing the first bit.
A vertex sharing its bit with a neighbour can change it. Such a vertex
meets at most one open test if it meets at most three tests in all.
-/
namespace ThreeEdges.Bits
open Finset SimpleGraph BK9 BK9.V3
abbrev Colour := Bool × Bool
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {H : Finset V} {c : V → Colour} {x y z : V}

def Good (G : SimpleGraph V) (H : Finset V) (c : V → Colour) :=
  ∀ x ∈ H, ∀ y ∈ H, G.Adj x y → c x ≠ c y

structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) : Prop where
  start : ∃ c, Good G H c
  two : ∀ x ∈ H, degIn G H x ≤ 2
  join : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y

def cell (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (c : V → Colour) (x : V) :=
  H.filter fun y => (y = x ∨ G.Adj y x) ∧ (c y).1 = (c x).1

theorem self_cell (a : x ∈ H) : x ∈ cell G H c x :=
  mem_filter.mpr ⟨a,.inl rfl,rfl⟩

variable (fr : Frame G H)
include fr

theorem together {x y} (a : x ∈ H) (b : y ∈ H) (e : G.Adj x y)
    (same : (c x).1 = (c y).1) : cell G H c x = cell G H c y := by
  have sub {i j} (p : i ∈ H) (q : j ∈ H) (g : G.Adj i j) (r : (c i).1 = (c j).1) :
      cell G H c i ⊆ cell G H c j := by
    intro k h
    obtain ⟨d,l,t⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨d,?_,t.trans r⟩
    rcases l with rfl|l
    · exact .inr g
    by_cases ne : k = j
    · exact .inl ne
    exact .inr (fr.join _ d _ q _ p ne l g.symm)
  exact Subset.antisymm (sub a b e same) (sub b a e.symm same.symm)

theorem short (proper : Good G H c) (a : x ∈ H) : (cell G H c x).card ≤ 2 := by
  have inj : Set.InjOn (fun y => (c y).2) ↑(cell G H c x) := by
    intro i u j v eq
    obtain ⟨p,r,s⟩ := mem_filter.mp u
    obtain ⟨q,t,h⟩ := mem_filter.mp v
    by_contra ne
    apply proper i p j q _ (Prod.ext (s.trans h.symm) eq)
    rcases r with rfl|r <;> rcases t with rfl|t
    · contradiction
    · exact t.symm
    · exact r
    exact fr.join _ p _ q _ a ne r t
  rw [← card_image_iff.mpr inj]
  exact (card_le_univ _).trans (by decide)

theorem turn (proper : Good G H c) (a : x ∈ H) (pair : 1 < (cell G H c x).card) :
    ∃ d, Good G H d ∧ (d x).1 ≠ (c x).1 ∧ ∀ v, v ≠ x → d v = c v := by
  let Q := (anchors G H x).image c
  have size : Q.card ≤ 2 := card_image_le.trans (fr.two x a)
  have ex : ∃ j : Bool, (!(c x).1,j) ∉ Q := by
    by_contra! no
    obtain ⟨y,h,ne⟩ := exists_mem_ne pair x
    obtain ⟨s,l,r⟩ := mem_filter.mp h
    have ym : c y ∈ Q := mem_image_of_mem c (mem_anchors.mpr ⟨s,(l.resolve_left ne).symm⟩)
    let k := !(c x).1
    have sub : insert (c y) ({(k,false),(k,true)} : Finset Colour) ⊆ Q :=
      insert_subset ym (insert_subset (no _) (singleton_subset_iff.mpr (no _)))
    have out : c y ∉ ({(k,false),(k,true)} : Finset Colour) := by
      have diff : (c y).1 ≠ k := by simp [k,r]
      simp only [mem_insert,mem_singleton]
      rintro (e|e) <;> exact diff (congrArg Prod.fst e)
    have := card_le_card sub
    rw [card_insert_of_notMem out,card_pair (by simp)] at this
    omega
  obtain ⟨j,n⟩ := ex
  let k : Colour := (!(c x).1,j)
  change k ∉ Q at n
  refine ⟨Function.update c x k,?_,by simp [k],fun _ h => Function.update_of_ne h _ _⟩
  intro i hi l hl e
  by_cases u : i = x
  · subst i
    rw [Function.update_self,Function.update_of_ne e.ne.symm]
    exact fun t => n (t.symm ▸ mem_image_of_mem c (mem_anchors.mpr ⟨hl,e⟩))
  rw [Function.update_of_ne u]
  by_cases v : l = x
  · subst l
    rw [Function.update_self]
    exact fun t => n (t ▸ mem_image_of_mem c (mem_anchors.mpr ⟨hi,e.symm⟩))
  rw [Function.update_of_ne v]
  exact proper _ hi _ hl e

def paint (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (c : V → Colour)
    (f : Finset V → Bool) (x : V) : Colour :=
  ((c x).1, (c x).2 ^^ f (cell G H c x))

theorem painted (proper : Good G H c) (f : Finset V → Bool) : Good G H (paint G H c f) := by
  intro x a y b e eq
  have k : (c x).1 = (c y).1 := (congrArg Prod.fst eq : (paint G H c f x).1 = _)
  apply proper _ a _ b e
  apply Prod.ext k
  have u := congrArg Prod.snd eq
  simp only [paint,together fr a b e k] at u
  simpa using u

end ThreeEdges.Bits
