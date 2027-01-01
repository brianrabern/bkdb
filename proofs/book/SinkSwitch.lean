import SinkOutside

/-! # A contact follows one exterior Kempe component -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}

omit [DecidableRel G.Adj] in
private theorem diff_closed {A B : Finset V} (sub : A ⊆ D) (p : Closed G D A) (q : Closed G D B) :
    Closed G D (A \ B) := fun _ k _ j e => mem_sdiff.mpr
  ⟨p _ (mem_sdiff.mp k).1 _ j e,fun l => (mem_sdiff.mp k).2 (q _ l _ (sub (mem_sdiff.mp k).1) e.symm)⟩

omit [DecidableRel G.Adj] in
/-- A sum of total one, nonnegative on every union of components,
is concentrated on a single component if the weights are integral. -/
theorem one_component {w : V → ℤ} (tot : ∑ v ∈ D, w v = 1)
    (pos : ∀ T ⊆ D, Closed G D T → 0 ≤ ∑ v ∈ T, w v) :
    ∃ C, Component G D C ∧ ∀ T ⊆ D, Closed G D T → ((∑ v ∈ T, w v) = 1 ↔ C ⊆ T) := by
  let good := fun T => Closed G D T ∧ 0 < ∑ v ∈ T, w v
  have all : good D := ⟨fun _ _ _ k _ => k,by omega⟩
  obtain ⟨A,k,best⟩ := exists_min_image (D.powerset.filter good) card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,all⟩⟩
  obtain ⟨s,h,t⟩ := mem_filter.mp k
  have sub := mem_powerset.mp s
  obtain ⟨v,i⟩ := ne_empty_iff_nonempty.mp (show A ≠ ∅ by rintro rfl; simp at t)
  obtain ⟨C,g,j⟩ := component_exists G (sub i)
  have ca : C ⊆ A := by
    intro y l
    have r := Reach.mono (g.conn _ j _ l) g.sub
    clear l
    induction r with
    | refl => exact i
    | tail _ e ih => exact h _ ih _ e.2 e.1
  have u : 0 < ∑ v ∈ C, w v := by
    by_contra! no
    have plus := sum_sdiff ca (f := w)
    have z := best (A \ C) (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans sub),
      diff_closed sub h g.closed,by omega⟩)
    exact z.not_gt (card_lt_card ⟨sdiff_subset,fun m => (mem_sdiff.mp (m i)).2 j⟩)
  refine ⟨C,g,fun T l f => ?_⟩
  have rest := pos (D \ T) sdiff_subset
    (diff_closed Subset.rfl (fun _ _ _ k _ => k) f)
  have a := sum_sdiff l (f := w)
  have big (B : Finset V) (e : B ⊆ D) (r : Closed G D B) (s : C ⊆ B) :
      0 < ∑ v ∈ B, w v := by
    have := pos (B \ C) (sdiff_subset.trans e) (diff_closed e r g.closed)
    have := sum_sdiff s (f := w)
    omega
  refine ⟨fun m y b => ?_,fun s => by have := big T l f s; omega⟩
  by_contra n
  have r := diff_closed (G := G) (A := D) Subset.rfl (fun _ _ _ k _ => k) f
  have inc : C ⊆ D \ T := by
    intro x o
    have path := Reach.mono (g.conn _ b _ o) g.sub
    clear o
    induction path with
    | refl => exact mem_sdiff.mpr ⟨g.sub b,n⟩
    | tail _ e ih => exact r _ ih _ e.2 e.1
  have := big _ sdiff_subset r inc
  omega

variable {a b : ℕ}
def bichrome (E : Finset V) (c : V → ℕ) (a b : ℕ) :=
  E.filter fun v => c v = a ∨ c v = b

def exchangeOn (T : Finset V) (c : V → ℕ) (a b : ℕ) (v : V) :=
  if v ∈ T then Equiv.swap a b (c v) else c v

omit [DecidableRel G.Adj] in
theorem exchangeOn.valid (col : FourOn G H c) (ha : a < 4) (hb : b < 4)
    (sub : U ⊆ bichrome H c a b) (h : Closed G (bichrome H c a b) U) :
    FourOn G H (exchangeOn U c a b) := by
  have cross (v) (i : v ∈ U) (u) (k : u ∈ H) (l : u ∉ U) (e : G.Adj v u) :
      Equiv.swap a b (c v) ≠ c u := by
    have n : ¬ (c u = a ∨ c u = b) := fun m => l (h v i u (mem_filter.mpr ⟨k,m⟩) e)
    rcases (mem_filter.mp (sub i)).2 with q|q <;> simp [q] <;> grind
  constructor
  · intro v k
    unfold exchangeOn
    split_ifs with i
    · rcases (mem_filter.mp (sub i)).2 with q|q <;> simp [q,ha,hb]
    exact col.bound _ k
  intro v i u j e
  unfold exchangeOn
  split_ifs with l m m
  · exact (Equiv.swap a b).injective.ne (col.valid _ i _ j e)
  · exact cross _ l _ j m e
  · exact (cross _ m _ i l e.symm).symm
  exact col.valid _ i _ j e

end ThreeEdges.Support.Policy
