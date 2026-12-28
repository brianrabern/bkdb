import Fork

/-! Splicing two solutions on the other cliques, one permutation
cycle at a time. The distance counts only low rows. -/
namespace Fork
open Relation Function Finset
variable {V Q : Type*}

structure Board (V Q : Type*) where
  clique : Q → Clique V
  allow : V → C → Prop

namespace Board
variable (B : Board V Q)

structure Solution where
  f : V → C
  π : Q → C → C
  legal : ∀ v, B.allow v (f v)
  inj : ∀ q, Injective (π q)
  ok : ∀ q, (B.clique q).Fits f (π q)

variable {B} (A D : B.Solution)

/-- If i takes A's color, the port holding it under D must follow. -/
abbrev Cycle (q : Q) := ReflTransGen (fun i j => A.π q i = D.π q j)

/-- A conflict enters at i and leaves in the same permutation cycle. -/
def Link (x y : V) : Prop :=
  ∃ q i j, x ∈ (B.clique q).rows i ∧ A.f x = D.π q i ∧
    Cycle A D q i j ∧ y ∈ (B.clique q).rows j ∧ D.f y = A.π q j

def Closed (R : V → Prop) := ∀ ⦃x y⦄, R x → Link A D x y → R y

def Hybrid (R : V → Prop) (H : B.Solution) :=
  (∀ v, R v → H.f v = A.f v) ∧ (∀ v, ¬ R v → H.f v = D.f v) ∧
  ∀ q i, H.π q i = A.π q i ∨ H.π q i = D.π q i

variable {A D} {R : V → Prop} {x y : V}

theorem splice (closed : Closed A D R) : ∃ H, Hybrid A D R H := by
  classical
  let T := fun q j => ∃ i x, R x ∧ x ∈ (B.clique q).rows i ∧
    A.f x = D.π q i ∧ Cycle A D q i j
  let f := fun v => if R v then A.f v else D.f v
  let π := fun q i => if T q i then A.π q i else D.π q i
  have follow (q i j) (m : T q i) (e : A.π q i = D.π q j) : T q j := by
    obtain ⟨k,v,mv,hv,d,p⟩ := m
    exact ⟨k,v,mv,hv,d,p.tail e⟩
  have inj (q) : Injective (π q) := by
    intro i j e
    unfold π at e
    split_ifs at e with a b b
    · exact A.inj q e
    · exact (b (follow q i j a e)).elim
    · exact (a (follow q j i b e.symm)).elim
    exact D.inj q e
  have ok (q) : (B.clique q).Fits f (π q) := by
    intro i v mv e
    unfold f π at e
    split_ifs at e with a b b
    · exact A.ok q i v mv e
    · exact b ⟨i,v,a,mv,e,.refl⟩
    · obtain ⟨k,u,ru,mu,d,p⟩ := b
      exact a (closed ru ⟨q,k,i,mu,d,p,mv,e⟩)
    exact D.ok q i v mv e
  have legal (v) : B.allow v (f v) := by
    unfold f
    split
    · exact A.legal v
    exact D.legal v
  refine ⟨⟨f,π,legal,inj,ok⟩,fun v m => ite_eq_left m,fun v m => ite_eq_right m,?_⟩
  intro q i
  by_cases h : T q i
  · exact Or.inl (ite_eq_left h)
  exact Or.inr (ite_eq_right h)

theorem forced (H : B.Solution) (hy : Hybrid A D R H) : Closed A D R := by
  intro x y rx e
  obtain ⟨q,i,j,mx,ex,p,my,ey⟩ := e
  have start : H.π q i = A.π q i := (hy.2.2 q i).resolve_right
    (fun d => H.ok q i x mx ((hy.1 x rx).trans (ex.trans d.symm)))
  have finish : H.π q j = A.π q j := by
    clear my ey
    induction p with
    | refl => exact start
    | @tail u v path edge ih =>
      rcases hy.2.2 q v with hit | d
      · exact hit
      have eq := H.inj q (ih.trans (edge.trans d.symm))
      rwa [← eq]
  by_contra no
  exact H.ok q j y my ((hy.2.1 y no).trans (ey.trans finish.symm))

theorem criterion (A D : B.Solution) (x y : V) :
    (∃ R H, R x ∧ ¬ R y ∧ Hybrid A D R H) ↔ ¬ ReflTransGen (Link A D) x y := by
  constructor
  · rintro ⟨R,H,rx,ny,h⟩ p
    apply ny
    clear ny
    induction p with
    | refl => exact rx
    | tail _ e ih => exact forced H h ih e
  intro no
  obtain ⟨H,h⟩ := splice (A := A) (D := D) (R := ReflTransGen (Link A D) x)
    (fun _ _ p e => p.tail e)
  exact ⟨_,H,.refl,no,h⟩

theorem changes (e : Link A D x y) : A.f x ≠ D.f x ∧ A.f y ≠ D.f y := by
  obtain ⟨q,i,j,mx,ex,_,my,ey⟩ := e
  exact ⟨fun d => D.ok q i x mx (d.symm.trans ex),fun d => A.ok q j y my (d.trans ey)⟩

variable [Fintype V]

def diff (A D : B.Solution) := univ.filter fun v => A.f v ≠ D.f v

/-- Choose the two repairs as close as possible on lows. Their clique
colorings are completely arbitrary. Every differing row is on a directed
walk between the two requirements. -/
theorem interval {p r : C → Prop} (ax : p (A.f x)) (dy : r (D.f y))
    (best : ∀ H K : B.Solution, p (H.f x) → r (K.f y) →
      (diff A D).card ≤ (diff H K).card) {v} (change : A.f v ≠ D.f v) :
    ReflTransGen (Link A D) x v ∧ ReflTransGen (Link A D) v y := by
  classical
  have m : v ∈ diff A D := mem_filter.mpr ⟨mem_univ _,change⟩
  constructor
  · let S := ReflTransGen (Link A D) x
    obtain ⟨H,h⟩ := splice (A := A) (D := D) (R := S) (fun _ _ a b => a.tail b)
    have keep := best H D (by rwa [h.1 x .refl]) dy
    have sub : diff H D ⊆ diff A D := by
      intro u mu
      have ne := (mem_filter.mp mu).2
      have a : S u := Classical.byContradiction (fun no => ne (h.2.1 u no))
      rw [h.1 u a] at ne
      exact mem_filter.mpr ⟨mem_univ _,ne⟩
    have mh : v ∈ diff H D := (eq_of_subset_of_card_le sub keep).symm ▸ m
    exact Classical.byContradiction (fun no => (mem_filter.mp mh).2 (h.2.1 v no))
  let S := fun u => ¬ ReflTransGen (Link A D) u y
  obtain ⟨K,k⟩ := splice (A := A) (D := D) (R := S) (fun _ _ a b t => a (t.head b))
  have keep := best A K ax (by rwa [k.2.1 y (fun no => no .refl)])
  have sub : diff A K ⊆ diff A D := by
    intro u mu
    have ne := (mem_filter.mp mu).2
    have a : ¬ S u := fun h => ne (k.1 u h).symm
    rw [k.2.1 u a] at ne
    exact mem_filter.mpr ⟨mem_univ _,ne⟩
  have mk : v ∈ diff A K := (eq_of_subset_of_card_le sub keep).symm ▸ m
  exact Classical.byContradiction (fun no => (mem_filter.mp mk).2 (k.1 v no).symm)

/-- Starting on D's side, insist on A's answer at x. All remaining
disagreements admit a schedule. Swapping the requirements reverses
the roles. -/
theorem from_end [DecidableEq V] {p r : C → Prop} (ax : p (A.f x)) (dy : r (D.f y))
    (best : ∀ H K : B.Solution, p (H.f x) → r (K.f y) →
      (diff A D).card ≤ (diff H K).card) :
    Schedule B.clique A.f (update D.f x (A.f x)) ((diff A D).erase x) := by
  classical
  apply schedule _ (fun q => ⟨A.π q,A.inj q,A.ok q⟩)
  · intro v out
    by_cases e : v = x
    · subst v; rw [update_self]
    rw [update_of_ne e]
    exact Classical.byContradiction (fun h =>
      out (mem_erase.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Ne.symm h⟩⟩))
  intro T sub
  let f := mix (update D.f x (A.f x)) A.f T
  have left : f x = A.f x := by simp [f,mix]
  have right (v) (ne : v ≠ x) (n : v ∉ T) : f v = D.f v := by
    simp [f,mix,n,ne]
  by_contra! good
  have valid (v) : B.allow v (f v) := by
    by_cases e : v = x
    · subst v; rw [left]; exact A.legal _
    by_cases m : v ∈ T
    · simpa [f,mix,m] using A.legal v
    rw [right v e m]; exact D.legal _
  choose π inj ok using (show ∀ q, ∃ π, Injective π ∧ (B.clique q).Fits f π from good)
  let H : B.Solution := ⟨f,π,valid,inj,ok⟩
  have le := best H D (by change p (f x); rwa [left]) dy
  have inc : diff H D ⊆ diff A D := by
    intro v mv
    have ne : f v ≠ D.f v := (mem_filter.mp mv).2
    by_cases e : v = x
    · subst v; rw [left] at ne
      exact mem_filter.mpr ⟨mem_univ _,ne⟩
    by_cases m : v ∈ T
    · exact (mem_erase.mp (sub.1 m)).2
    exact (ne (right v e m)).elim
  apply sub.2
  intro v mv
  obtain ⟨ne,m⟩ := mem_erase.mp mv
  have n : v ∈ diff H D := (eq_of_subset_of_card_le inc le).symm ▸ m
  exact Classical.byContradiction (fun h => (mem_filter.mp n).2 (right v ne h))

end Board
end Fork
