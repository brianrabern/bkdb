import FourLowEdges

/-! # Colour the exterior of a low triangle with two disjoint palettes -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

variable {H I Z : Finset V}

namespace SparseLows

def Paint (F : SimpleGraph V) (A : Finset V) (c : V → ℕ) :=
  (∀ v ∈ A, c v < 2) ∧ ∀ x ∈ A, ∀ y ∈ A, F.Adj x y → c x ≠ c y

def mix (H : Finset V) (c d : V → ℕ) (v : V) := if v ∈ H then c v else d v + 2

variable {c₁ c₂ : V → ℕ}
omit [DecidableRel F.Adj] in
theorem palette (high : Paint F H c₁) (low : Paint F U c₂) (sub : B ⊆ H ∪ U) :
    FourOn F B (mix H c₁ c₂) := by
  have u {v} (h : v ∈ B) (n : v ∉ H) := (mem_union.mp (sub h)).resolve_left n
  constructor
  · intro v hv
    unfold mix
    split
    next k => exact (high.1 _ k).trans (by decide)
    next n => have := low.1 _ (u hv n); omega
  intro x hx y hy e
  unfold mix
  split <;> split
  · exact high.2 x (by assumption) y (by assumption) e
  next h _ => have := high.1 _ h; omega
  next _ h => have := high.1 _ h; omega
  next a b => have := low.2 _ (u hx a) _ (u hy b) e; omega

omit [DecidableEq V] in
theorem unique (one : ∀ v ∈ H, degIn F H v ≤ 1) (hv : v ∈ H)
    (hx : x ∈ H) (hy : y ∈ H) (vx : F.Adj v x) (vy : F.Adj v y) : x = y :=
  card_le_one.mp (one v hv) _ (mem_anchors.mpr ⟨hx,vx⟩) _ (mem_anchors.mpr ⟨hy,vy⟩)

theorem together (one : ∀ v ∈ H, degIn F H v ≤ 1) (high : Paint F H c₁)
    (xh : x ∈ H) (hy : y ∈ H) (miss : ¬ F.Adj x y) : ∃ c, Paint F H c ∧ c x = c y := by
  let c (v : V) := if v = x then c₁ y else if F.Adj x v then 1 - c₁ y else c₁ v
  have bound := high.1 y hy
  have step {v} (xv : F.Adj x v) : c x ≠ c v := by
    simp [c,xv.ne.symm,xv]
    omega
  refine ⟨c,⟨?_,?_⟩,by by_cases eq : y = x <;> simp [c,miss,eq]⟩
  · intro v hv
    have := high.1 _ hv
    unfold c
    split_ifs <;> omega
  intro u hu v hv e
  by_cases ux : u = x
  · subst u
    exact step e
  by_cases vx : v = x
  · subst v
    exact (step e.symm).symm
  · have a : ¬ F.Adj x u := fun k => vx (unique one hu hv xh e k.symm)
    have b : ¬ F.Adj x v := fun k => ux (unique one hv hu xh e.symm k.symm)
    simpa [c,ux,vx,a,b] using high.2 _ hu _ hv e


theorem sum_split (F : SimpleGraph V) [DecidableRel F.Adj] (sub : T ⊆ L) :
    degreeSum F L = degreeSum F T + degreeSum F (L \ T) + 2 * crossing F (L \ T) T := by
  have dis := disjoint_sdiff (s := T) (t := L)
  have eq : degreeSum F (T ∪ (L \ T)) =
      degreeSum F T + crossing F (L \ T) T + (crossing F T (L \ T) + degreeSum F (L \ T)) := by
    unfold degreeSum crossing
    rw [sum_union dis]
    simp only [degIn_union dis,sum_add_distrib]
  rw [union_sdiff_of_subset sub,crossing_comm F T] at eq
  omega

theorem edge_cover (bound : degreeSum F U ≤ 2) (hx : x ∈ U) (hy : y ∈ U) (e : F.Adj x y) :
    ∀ a ∈ U, ∀ b ∈ U, F.Adj a b → a = x ∨ b = x := by
  have le : 1 ≤ crossing F (U \ {x}) {x} := by
    simp only [crossing,sum_singleton]
    exact card_pos.mpr ⟨y,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hy,by simp [e.ne.symm]⟩,e⟩⟩
  have eq := sum_split F (singleton_subset_iff.mpr hx)
  intro a ha b hb ab
  by_contra! ne
  have := (angle ab (show a ∈ U \ {x} by simp [ha,ne.1]) (by simp [hb,ne.2])).2
  omega

theorem spare (bound : degreeSum F U ≤ 2) (miss : ¬ ∃ a ∈ U, ∃ b ∈ U,
    F.Adj a b ∧ F.Adj x a ∧ F.Adj x b) :
    ∃ d, Paint F U d ∧ ∀ v ∈ U, F.Adj x v → d v = 0 := by
  by_cases edge : ∃ a ∈ U, ∃ b ∈ U, F.Adj a b
  · obtain ⟨a,ha,b,hb,e⟩ := edge
    have good {u v} (hu : u ∈ U) (hv : v ∈ U) (uv : F.Adj u v) (no : ¬ F.Adj x u) :
        ∃ d, Paint F U d ∧ ∀ w ∈ U, F.Adj x w → d w = 0 := by
      refine ⟨fun w => if w = u then 1 else 0,⟨by intros; dsimp; split <;> decide,?_⟩,?_⟩
      · intro y hy z hz yz
        rcases edge_cover bound hu hv uv _ hy _ hz yz with rfl | rfl
        · simp [yz.ne.symm]
        · simp [yz.ne]
      intro w _ xw
      exact ite_eq_right (show w ≠ u from fun eq => no (eq ▸ xw))
    by_cases xa : F.Adj x a
    · exact good hb ha e.symm (fun xb => miss ⟨a,ha,b,hb,e,xa,xb⟩)
    exact good ha hb e xa
  exact ⟨fun _ => 0,⟨by intros; dsimp; decide,fun a ha b hb ab => (edge ⟨a,ha,b,hb,ab⟩).elim⟩,
    fun _ _ _ => rfl⟩
end SparseLows
end ThreeEdges.Support.Policy
