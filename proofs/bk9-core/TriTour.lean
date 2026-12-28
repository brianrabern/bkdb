import TriCore

/-! Follow one high blank. Count incidences at which it can leave
the triangle, including the one it came from. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v : V}


inductive Turn (G : SimpleGraph V) (Q : Finset V) (f : V → C) (i : V) :
    (V → C) → V → Prop
  | start : Turn G Q f i f i
  | pivot {g u v} : Turn G Q f i g u → v ∈ Q → Once G g u v →
      Turn G Q f i (update g u (g v)) v

variable {f g : V → C} {i j : V}

omit [Fintype V] [DecidableRel G.Adj] in
theorem Turn.good (p : Turn G Q f i g u) (m : i ∈ Q) (h : Hole G f i) :
    u ∈ Q ∧ Hole G g u ∧ (∀ z ∉ Q, g z = f z) ∧
    (Q.erase u).image g = (Q.erase i).image f := by
  induction p with
  | start => exact ⟨m,h,fun _ _ => rfl,rfl⟩
  | @pivot g u v _ l s ih =>
    obtain ⟨mu,o,keep,eq⟩ := ih
    refine ⟨l,s.slide o,fun z nz => (update_of_ne (show z ≠ u by rintro rfl; contradiction)
      (g v) g).trans (keep z nz),?_⟩
    rw [← eq]
    ext a
    constructor
    · intro k
      obtain ⟨z,n,rfl⟩ := mem_image.mp k
      by_cases d : z = u
      · subst z
        rw [update_self]
        exact mem_image_of_mem _ (mem_erase.mpr ⟨s.1.ne.symm,l⟩)
      rw [update_of_ne d]
      exact mem_image_of_mem _ (mem_erase.mpr ⟨d,(mem_erase.mp n).2⟩)
    intro k
    obtain ⟨z,n,rfl⟩ := mem_image.mp k
    by_cases d : z = v
    · subst z
      exact mem_image.mpr ⟨u,mem_erase.mpr ⟨s.1.ne,mu⟩,update_self ..⟩
    exact mem_image.mpr ⟨z,mem_erase.mpr ⟨d,(mem_erase.mp n).2⟩,update_of_ne (mem_erase.mp n).1 ..⟩

noncomputable def ports (G : SimpleGraph V) (Q : Finset V) (f : V → C) (i : V) :=
  Q.filter fun u => ∃ g, Turn G Q f i g u

noncomputable def donors (G : SimpleGraph V) (Q : Finset V) (f : V → C) (i u : V) :=
  (univ : Finset V).filter fun y => y ∉ Q ∧ ∃ g, Turn G Q f i g u ∧ Once G g u y

noncomputable def ways (G : SimpleGraph V) (Q : Finset V) (f : V → C) (i : V) :=
  ∑ u ∈ ports G Q f i, #(donors G Q f i u)

omit [DecidableRel G.Adj] in
theorem donor_iff : y ∈ donors G Q f i u ↔ y ∉ Q ∧ ∃ g, Turn G Q f i g u ∧ Once G g u y :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [DecidableRel G.Adj] in
theorem entered (m : i ∈ Q) : i ∈ ports G Q f i := mem_filter.mpr ⟨m,f,.start⟩

theorem budget (bad : ¬G.Colorable 4) (T : Triple G Q) (m : i ∈ Q) (h : Hole G f i)
    (k : u ∈ ports G Q f i) :
    4 ≤ #(ports G Q f i) + #(donors G Q f i u) ∧
    (#(donors G Q f i u) ≤ 1 → ∀ g, Turn G Q f i g u →
      ∀ j ∈ Q, j ≠ u → Once G g u j) := by
  let P := ports G Q f i
  let D := donors G Q f i u
  let A := P.erase u ∪ D
  have sub : P ⊆ Q := filter_subset _ _
  have d : Disjoint (P.erase u) D := disjoint_left.mpr fun v l r =>
    (donor_iff.mp r).1 (sub (mem_erase.mp l).2)
  have size : #A + 1 = #P + #D := by
    unfold A
    rw [card_union_of_disjoint d,card_erase_of_mem (show u ∈ P from k)]
    have : 0 < #P := card_pos.mpr ⟨_,k⟩
    omega
  have stop {g} (p : Turn G Q f i g u) (y) (s : Once G g u y) : y ∈ A := by
    by_cases n : y ∈ Q
    · exact mem_union_left _ (mem_erase.mpr ⟨s.1.ne.symm,mem_filter.mpr ⟨n,_,p.pivot n s⟩⟩)
    exact mem_union_right _ (donor_iff.mpr ⟨n,g,p,s⟩)
  have mu := sub k
  obtain ⟨g,p⟩ := (mem_filter.mp k).2
  have run {w} (a : Turn G Q f i w u) (le : #A ≤ 3) :=
    jam bad (a.good m h).2.1 (T.high _ mu) A le (stop a)
  have b : 4 ≤ #P + #D := by
    by_contra! less
    have := (run p (by omega)).2.1
    omega
  refine ⟨b,fun one w a j l ne => ?_⟩
  change #D ≤ 1 at one
  have bound := card_le_card sub
  rw [T.size] at bound
  have eq : P = Q := eq_of_subset_of_card_le sub (by rw [T.size]; omega)
  apply (run a (by omega)).2.2.1
  exact mem_union_left _ (mem_erase.mpr ⟨ne,eq.symm ▸ l⟩)

theorem forkCount (bad : ¬G.Colorable 4) (T : Triple G Q) (m : i ∈ Q) (h : Hole G f i) :
    4 ≤ ways G Q f i ∨
      (ports G Q f i = Q ∧ ∀ u ∈ Q, #(donors G Q f i u) = 1) := by
  let P := ports G Q f i
  let D := donors G Q f i
  have mi : i ∈ P := entered m
  have sub : P ⊆ Q := filter_subset _ _
  have lo : 2 ≤ #P := by
    by_contra! small
    have stop (y) (s : Once G f i y) : y ∈ G.neighborFinset i \ Q := by
      refine mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr s.1,fun l => ?_⟩
      have my : y ∈ P := mem_filter.mpr ⟨l,_,Turn.start.pivot l s⟩
      exact s.1.ne (card_le_one.mp (by omega : #P ≤ 1) i mi y my)
    have pair := (jam bad h (T.high _ m) _ (T.outside m).le stop).2.2.2
    obtain ⟨a,b,d,eq⟩ := card_eq_two.mp (show #(Q.erase i) = 2 by rw [card_erase_of_mem m,T.size])
    have l := mem_erase.mp (show a ∈ Q.erase i by simp [eq])
    have r := mem_erase.mp (show b ∈ Q.erase i by simp [eq])
    exact h _ l.1 _ r.1 (T.clique l.2 r.2 d) (pair a (by simp [l.2]) (T.clique m l.2 l.1.symm)
      b (by simp [r.2]) (T.clique m r.2 r.1.symm))
  have le (u) (k : u ∈ P) : 4 ≤ #P + #(D u) := (budget bad T m h k).1
  by_cases big : 4 ≤ ∑ u ∈ P, #(D u)
  · exact .inl big
  have eq : P = Q := by
    apply eq_of_subset_of_card_le sub
    rw [T.size]
    by_contra! sm
    have b : ∑ _u ∈ P, (2 : ℕ) ≤ ∑ u ∈ P, #(D u) :=
      sum_le_sum fun v k => by have := le v k; omega
    rw [sum_const,nsmul_eq_mul,show #P = 2 by omega] at b
    omega
  have n : #P = 3 := eq ▸ T.size
  have one (v) (k : v ∈ P) : 1 ≤ #(D v) := by have := le v k; omega
  right
  refine ⟨eq,fun u l => ?_⟩
  have k : u ∈ P := eq.symm ▸ l
  have sm : ∑ _v ∈ P.erase u, (1 : ℕ) ≤ ∑ v ∈ P.erase u, #(D v) :=
    sum_le_sum fun v b => one v (mem_erase.mp b).2
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem k,n] at sm
  have w := add_sum_erase P (fun v => #(D v)) k
  change #(D u) = 1
  have := one u k
  omega

end Reopen.Door.Clear.Tri
