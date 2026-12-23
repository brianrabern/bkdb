import SevenFinish

/-! # XI §3. Merging one-high outputs into their chosen inputs -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q T F : Finset V} {P : Finset (Finset V)} {x y v w a : V}

variable {B : Finset V → Finset V} {i : Finset V → V} {c : V → ℕ}

namespace Allocation
variable (m : Allocation G S P F C x y B i)
include m

/-- Each contributing original eight position is alone in its group on
the given cycle. Outside the group carrying x at most y is added. -/
theorem sparse (f : V → V) (l : V → Finset V)
    (fixed : ∀ v ∈ eightHighs G S P, f v = v ∧ l v = group P v)
    (T Q : Finset V) (ne : Q ≠ l (f x)) :
    edgeDegree ((B C).image f ∪ (B T).image f) l Q ≤ 3 := by
  let K (U) := (B U ∩ eightHighs G S P).filter (fun v => group P v = Q)
  have inc (U) (v) (h : v ∈ (B U).image f) (same : l v = Q) : v ∈ K U ∨ v = f y := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rcases m.seven_or_eight (m.sub U hz) with s | e
    · rw [m.pair,mem_insert,mem_singleton] at s
      rcases s with rfl | rfl
      · exact (ne same.symm).elim
      exact .inr rfl
    obtain ⟨eq,k⟩ := fixed z e
    rw [eq] at same ⊢
    exact .inl (mem_filter.mpr ⟨mem_inter.mpr ⟨hz,e⟩,k.symm.trans same⟩)
  have cover : ((B C).image f ∪ (B T).image f).filter (fun v => l v = Q) ⊆
      insert (f y) (K C ∪ K T) := by
    intro v hv
    obtain ⟨k,same⟩ := mem_filter.mp hv
    rw [mem_insert,mem_union]
    rcases mem_union.mp k with h | h
    · exact (inc C v h same).elim (fun h => .inr (.inl h)) Or.inl
    exact (inc T v h same).elim (fun h => .inr (.inr h)) Or.inl
  have a : (K C).card ≤ 1 := m.eight_budget C Q
  have b : (K T).card ≤ 1 := m.eight_budget T Q
  have := card_union_le (K C) (K T)
  have := card_insert_le (f y) (K C ∪ K T)
  exact (card_le_card cover).trans (by omega)

end Allocation

structure Merge (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (F C : Finset V) (x y : V)
    (B : Finset V → Finset V) (i : Finset V → V) : Prop extends Allocation G S P F C x y B i where
  single_high : Set.InjOn (group P) ↑(sevenHighs G S P)

def merge (P : Finset (Finset V)) (i : Finset V → V) (v : V) :=
  if (group P v).card = 3 then i (group P v) else v

namespace Merge
variable (m : Merge G S P F C x y B i)
include m

omit m [Finite V] in
theorem fixed (e : v ∈ eightHighs G S P) : merge P i v = v :=
  ite_eq_right (by have := (mem_filter.mp e).2;omega)

omit [Finite V] in
theorem seven (s : v ∈ sevenHighs G S P) : group P v ∈ sevens P :=
  mem_filter.mpr ⟨m.group_mem (mem_filter.mp s).1,(mem_filter.mp s).2⟩

theorem route (h : v ∈ highs G S) : merge P i v ∈ eightHighs G S P := by
  rcases m.seven_or_eight h with s | e
  · rw [merge,ite_eq_left (mem_filter.mp s).2]
    exact (m.supply _ (m.seven s)).1
  rw [fixed e]
  exact e

theorem distinct (hu : v ∈ highs G S) (hw : w ∈ highs G S)
    (av : ∀ Q ∈ sevens P, i Q ≠ v) (aw : ∀ Q ∈ sevens P, i Q ≠ w)
    (eq : merge P i v = merge P i w) : v = w := by
  rcases m.seven_or_eight hu with sv | ev <;> rcases m.seven_or_eight hw with sw | ew
  · rw [merge,merge,ite_eq_left (mem_filter.mp sv).2,ite_eq_left (mem_filter.mp sw).2] at eq
    exact m.single_high sv sw (m.inj (m.seven sv) (m.seven sw) eq)
  · rw [fixed ew,merge,ite_eq_left (mem_filter.mp sv).2] at eq
    exact (aw _ (m.seven sv) eq).elim
  · rw [fixed ev,merge,ite_eq_left (mem_filter.mp sw).2] at eq
    exact (av _ (m.seven sw) eq.symm).elim
  rwa [fixed ev,fixed ew] at eq

theorem seats (h : v ∈ B T) (k : w ∈ B Q) (eq : merge P i v = merge P i w) : v = w :=
  m.distinct (m.sub T h) (m.sub Q k)
    (fun _ q e => m.unused _ q T (e.symm ▸ h)) (fun _ q e => m.unused _ q Q (e.symm ▸ k)) eq

theorem disjoint_images : Pairwise fun U T =>
    Disjoint ((B U).image (merge P i)) ((B T).image (merge P i)) := by
  intro U T ne
  apply Finset.disjoint_left.mpr
  intro z hz k
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv,eq⟩ := mem_image.mp k
  exact disjoint_left.mp (m.dis ne) hu ((m.seats hv hu eq) ▸ hv)

theorem ready (col : GroupColour P (eightHighs G S P) c)
    (inj : ∀ T, Set.InjOn c ↑((B T).image (merge P i)))
    (diff : ∀ v ∈ (B C).image (merge P i), c v ≠ c (merge P i x))
    (eight : ∀ v ∈ eightLows G S P, Repeat G S (c ∘ merge P i) v) : False := by
  apply m.finish (c := c ∘ merge P i) _ _ _ _ eight
  · refine ⟨fun v hv => col.bound _ (m.route hv),?_⟩
    intro u hu v hv same eq
    rcases m.seven_or_eight hu with su | eu
    · exact m.single_high su (mem_filter.mpr ⟨hv,by rw [← same];exact (mem_filter.mp su).2⟩) same
    have ev : v ∈ eightHighs G S P := mem_filter.mpr ⟨hv,by rw [← same];exact (mem_filter.mp eu).2⟩
    simp only [Function.comp_apply,fixed eu,fixed ev] at eq
    exact col.proper u eu v ev same eq
  · exact fun T u hu v hv eq => m.seats hu hv (inj T (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) eq)
  · exact fun v hv => diff _ (mem_image_of_mem _ hv)
  intro Q q
  obtain ⟨z,zq,zh⟩ := m.contains Q (mem_filter.mp q).1
  refine ⟨z,zq,zh,?_⟩
  simp only [Function.comp_apply,fixed (m.supply Q q).1]
  rw [merge,m.group_eq (mem_filter.mp q).1 zq,ite_eq_left (mem_filter.mp q).2]

end Merge
end BK9.V3.Static
