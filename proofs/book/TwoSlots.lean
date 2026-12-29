import OneArrow

/-! # Two outgoing places per vertex

Each clique of order five in such a graph uses all ten places
internally. A set with at most one outgoing arc cannot split it.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V : Type} [DecidableEq V] {H W A : Finset V}

abbrev Head (V : Type) := V × Bool → V
def places (W : Finset V) := W ×ˢ (univ : Finset Bool)
def link (f : Head V) (e : V × Bool) : Finset V := {e.1,f e}

def graph (f : Head V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((∃ i, f (x,i) = y) ∨ (∃ i, f (y,i) = x))
  symm := by constructor; exact fun _ _ e => ⟨e.1.symm,e.2.symm⟩
  loopless := by constructor; exact fun _ e => e.1 rfl

variable {f : Head V}

omit [DecidableEq V] in
theorem slots (W : Finset V) : (places W).card = 2 * W.card := by simp [places,mul_comm]

omit [DecidableEq V] in
theorem used {e : V × Bool} : e ∈ places W ↔ e.1 ∈ W := by simp [places]

theorem linked {x y : V} (a : x ∈ W) (b : y ∈ W) (e : (graph f).Adj x y) :
    ({x,y} : Finset V) ∈ (places W).image (link f) := by
  rcases e.2 with ⟨i,h⟩|⟨i,h⟩
  · exact mem_image.mpr ⟨(x,i),used.mpr a,by simp [link,h]⟩
  exact mem_image.mpr ⟨(y,i),used.mpr b,by simp [link,h,pair_comm]⟩

def Five (f : Head V) (W : Finset V) : Prop := W.card = 5 ∧ CliqueOn (graph f) W

theorem Five.full (h : Five f W) :
    (places W).image (link f) = W.powersetCard 2 ∧ Set.InjOn (link f) ↑(places W) := by
  have sub : W.powersetCard 2 ⊆ (places W).image (link f) := by
    intro P m
    obtain ⟨a,k⟩ := mem_powersetCard.mp m
    obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp k
    have l := a (mem_insert_self ..)
    have r := a (mem_insert_of_mem (mem_singleton_self y))
    exact linked l r (h.2 x l y r n)
  have size : (W.powersetCard 2).card = (places W).card := by
    rw [card_powersetCard,slots,h.1]; decide
  exact ⟨(eq_of_subset_of_card_le sub (card_image_le.trans size.ge)).symm,
    card_image_iff.mp (le_antisymm card_image_le (size.ge.trans (card_le_card sub)))⟩

theorem Five.inside (h : Five f W) {e : V × Bool} (m : e.1 ∈ W) : f e ∈ W ∧ e.1 ≠ f e := by
  have a : link f e ∈ W.powersetCard 2 := h.full.1 ▸ mem_image_of_mem _ (used.mpr m)
  obtain ⟨s,t⟩ := mem_powersetCard.mp a
  exact ⟨s (mem_insert_of_mem (mem_singleton_self _)),fun n => by simp [link,n] at t⟩

/-- The sole possible exit is paid for at a specified place. -/
def Narrow (f : Head V) (A : Finset V) (e : V × Bool) :=
  ∀ t, t.1 ∈ A → t ≠ e → f t ∈ A

theorem Five.trapped (h : Five f W) {e} (out : Narrow f A e) (touch : (W ∩ A).Nonempty) :
    W ⊆ A := by
  let B := W ∩ A
  have sub : (places B).image (link f) ⊆ insert (link f e) (B.powersetCard 2) := by
    intro P a
    obtain ⟨t,m,rfl⟩ := mem_image.mp a
    by_cases k : t = e
    · exact mem_insert.mpr (.inl (congrArg _ k))
    have b := used.mp m
    have c := h.inside (e := t) (mem_inter.mp b).1
    exact mem_insert_of_mem (mem_powersetCard.mpr
      ⟨insert_subset b (singleton_subset_iff.mpr (mem_inter.mpr ⟨c.1,out _ (mem_inter.mp b).2 k⟩)),
        card_pair c.2⟩)
  have inc : places B ⊆ places W := fun t m => used.mpr (mem_inter.mp (used.mp m)).1
  have bound := (card_le_card sub).trans (card_insert_le ..)
  rw [card_image_iff.mpr (h.full.2.mono (by exact_mod_cast inc)),slots,card_powersetCard] at bound
  have low : 0 < B.card := card_pos.mpr touch
  have big : 5 ≤ B.card := by
    by_contra! n
    interval_cases B.card <;> contradiction
  exact (eq_of_subset_of_card_le (show B ⊆ W from inter_subset_left)
    (h.1.le.trans big)).symm.subset.trans inter_subset_right

theorem Five.disjoint (h : Five f W) (k : Five f A) (ne : W ≠ A) : Disjoint W A := by
  apply Finset.disjoint_left.mpr
  intro v a b
  have inc := h.trapped (e := (v,false)) (A := A)
    (fun t m _ => (k.inside (e := t) m).1) ⟨v,mem_inter.mpr ⟨a,b⟩⟩
  exact ne (eq_of_subset_of_card_le inc (k.1.trans h.1.symm).le)


theorem brooks [Fintype V] (no : ∀ W ⊆ H, ¬ Five f W) : ColOn (graph f) H 4 := by
  classical
  by_contra bad
  obtain ⟨U,sub,F,le,h,_⟩ := exists_criticalOn bad
  let inc (x : V) := (places U).filter fun t => f t = x
  have bound (x) (a : x ∈ U) : degIn F U x ≤ 2 + (inc x).card := by
    have ss : anchors F U x ⊆ (univ.image fun i => f (x,i)) ∪ (inc x).image Prod.fst := by
      intro y b
      obtain ⟨u,g⟩ := mem_anchors.mp b
      rcases (le g).2 with ⟨i,d⟩|⟨i,d⟩
      · exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,d⟩)
      exact mem_union_right _ (mem_image.mpr ⟨(y,i),mem_filter.mpr ⟨used.mpr u,d⟩,rfl⟩)
    exact (card_le_card ss).trans ((card_union_le ..).trans
      (Nat.add_le_add (card_image_le.trans (by simp)) card_image_le))
  have total : ∑ x ∈ U, (inc x).card ≤ 2 * U.card := by
    simp only [inc,card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _t ∈ places U, 1 := sum_le_sum fun t _ => by
        rw [sum_ite_eq]; split <;> omega
      _ = _ := by simp [slots]
  have low (x) (a : x ∈ U) : 4 ≤ degIn F U x := h.min_degree a
  have b := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul] at b
  have reg := (sum_eq_sum_iff_of_le low).mp (by
    have l := sum_le_sum low
    rw [sum_const,smul_eq_mul] at l ⊢
    omega)
  have cl := h.crit.clique_of_degIn_le (by decide) (fun x a => (reg x a).ge)
  exact no _ sub ⟨cl.card_eq,fun _ a _ k n => le (cl.isClique a k n)⟩

end ThreeEdges.Slots
