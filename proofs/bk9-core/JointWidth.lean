import Layer
import Mathlib.Logic.Relation

/-! Exact width for unrestricted repairs. Two clique colorings can
pass through a common set of k+1 exceptional rows by leaving just
one of them occupied on each side of a slide. -/
namespace Reopen.Joint
open Finset Relation Function
open scoped Classical

variable {W Q : Type} [Fintype W] {B : Net W Q} {k : ℕ}
abbrev State (W : Type) := W → Option C

def Allows (B : Net W Q) (p : Witness Q) (w : W) (c : C) :=
  ∀ q s, B q s = w → c ≠ p q s.1

noncomputable def bad (B : Net W Q) (p r : Witness Q) :=
  univ.filter fun w => ¬∃ c, Allows B p w c ∧ Allows B r w c

noncomputable def holes (f : State W) := univ.filter fun w => f w = none

structure Fits (B : Net W Q) (k : ℕ) (p : Witness Q) (f : State W) : Prop where
  perm : ∀ q, Injective (p q)
  bound : #(holes f) ≤ k
  ok : ∀ w c, f w = some c → Allows B p w c

def Edit (f g : State W) :=
  (∃ a, ∀ w, w ≠ a → f w = g w) ∨
  ∃ a b, f b = none ∧ g a = none ∧ ∀ w, w ≠ a → w ≠ b → f w = g w

def Low (B : Net W Q) (k : ℕ) (f g : State W) :=
  (∃ p, Fits B k p f) ∧ (∃ r, Fits B k r g) ∧ Edit f g

def Node (B : Net W Q) (k : ℕ) (p : Witness Q) :=
  (∀ q, Injective (p q)) ∧ #(bad B p p) ≤ k

/-- Switch one clique, or a set of cliques through a common row. -/
def High (B : Net W Q) (k : ℕ) (p r : Witness Q) :=
  Node B k p ∧ Node B k r ∧ #(bad B p r) ≤ k+1 ∧
    ((∃ q, ∀ i, i ≠ q → p i = r i) ∨ (∃ w, ∀ i, ¬Meets B i w → p i = r i))

variable {p r : Witness Q} {f g : State W}

theorem Fits.node (h : Fits B k p f) : Node B k p := by
  refine ⟨h.perm,(card_le_card ?_).trans h.bound⟩
  intro w m
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra ne
  obtain ⟨c,e⟩ := Option.ne_none_iff_exists'.mp ne
  exact (mem_filter.mp m).2 ⟨c,h.ok w c e,h.ok w c e⟩

/-- Arbitrary edits while keeping a clique witness fixed.
Fill available holes before creating any new ones. -/
theorem fixed (a : Fits B k p f) (b : Fits B k p g) : ReflTransGen (Low B k) f g := by
  have run {u v : State W} (x : Fits B k p u) (y : Fits B k p v)
      (sub : holes u ⊆ holes v ∨ holes v ⊆ holes u) : ReflTransGen (Low B k) u v := by
    let z := fun (S : Finset W) w => if w ∈ S then v w else u w
    have good (S) : Fits B k p (z S) := by
      refine ⟨x.perm,?_,?_⟩
      · have inc : holes (z S) ⊆ holes u ∪ holes v := by
          intro w m
          simp only [holes,mem_union,mem_filter,mem_univ,true_and,z] at m ⊢
          split at m <;> simp [m]
        have le := card_le_card inc
        rcases sub with s|s
        · rw [union_eq_right.mpr s] at le; exact le.trans y.bound
        rw [union_eq_left.mpr s] at le; exact le.trans x.bound
      intro w c e
      unfold z at e
      split at e
      · exact y.ok _ _ e
      exact x.ok _ _ e
    have go (S) : ReflTransGen (Low B k) u (z S) := by
      induction S using Finset.induction_on with
      | empty => simpa [z] using (ReflTransGen.refl : ReflTransGen (Low B k) u u)
      | @insert w S _ ih =>
        refine .tail ih ⟨⟨p,good S⟩,⟨p,good _⟩,.inl ⟨w,fun i ne => ?_⟩⟩
        simp [z,ne]
    simpa [z] using go univ
  let v := fun w => if f w = none then g w else f w
  have sub : holes v ⊆ holes f ∩ holes g := by
    intro w
    simp [holes,v]
    split <;> grind
  have ok : Fits B k p v := by
    refine ⟨a.perm,(card_le_card (sub.trans inter_subset_left)).trans a.bound,?_⟩
    intro w c e
    unfold v at e
    split at e
    · exact b.ok _ _ e
    exact a.ok _ _ e
  exact (run a ok (.inr (sub.trans inter_subset_left))).trans
    (run ok b (.inl (sub.trans inter_subset_right)))

theorem bridge (a : Node B k p) (b : Node B k r) (m : #(bad B p r) ≤ k+1) :
    ∃ u v, Fits B k p u ∧ Fits B k r v ∧ (u = v ∨ Edit u v) := by
  let D := bad B p r
  have avail (w) (h : w ∉ D) : ∃ c, Allows B p w c ∧ Allows B r w c := by
    by_contra no
    exact h (mem_filter.mpr ⟨mem_univ _,no⟩)
  let base : State W := fun w => if h : w ∈ D then none else some (avail w h).choose
  have ok (w c) (e : base w = some c) : Allows B p w c ∧ Allows B r w c := by
    unfold base at e
    split at e
    · contradiction
    next h => exact Option.some.inj e ▸ (avail w h).choose_spec
  have sub : holes base ⊆ D := by
    intro w t
    by_contra out
    simpa [base,out] using (mem_filter.mp t).2
  by_cases small : #D ≤ k
  · have le := (card_le_card sub).trans small
    exact ⟨base,base,⟨a.1,le,fun w c e => (ok w c e).1⟩,
      ⟨b.1,le,fun w c e => (ok w c e).2⟩,.inl rfl⟩
  let put := fun (w : W) (c : C) (u : W) => if u = w then some c else base u
  have bound (w) (mw : w ∈ D) (c) : #(holes (put w c)) ≤ k := by
    have le : holes (put w c) ⊆ D.erase w := by
      intro u mu
      have t := (mem_filter.mp mu).2
      have ne : u ≠ w := by rintro rfl; simp [put] at t
      exact mem_erase.mpr ⟨ne,sub (mem_filter.mpr ⟨mem_univ _,by simpa [put,ne] using t⟩)⟩
    have := card_le_card le
    have := card_erase_add_one mw
    change #D ≤ k+1 at m
    omega
  have pick {s : Witness Q} (n : Node B k s) : ∃ w ∈ D, ∃ c, Allows B s w c := by
    obtain ⟨w,t,out⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt n.2 (lt_of_not_ge small))
    refine ⟨w,t,?_⟩
    by_contra no
    exact out (mem_filter.mpr ⟨mem_univ _,fun ⟨c,u,_⟩ => no ⟨c,u⟩⟩)
  obtain ⟨x,hx,c,hc⟩ := pick a
  obtain ⟨y,hy,d,hd⟩ := pick b
  refine ⟨put x c,put y d,⟨a.1,bound x hx c,?_⟩,⟨b.1,bound y hy d,?_⟩,.inr ?_⟩
  · intro u t e
    unfold put at e
    split at e
    · simp_all only [Option.some.injEq]
    exact (ok _ _ e).1
  · intro u t e
    unfold put at e
    split at e
    · simp_all only [Option.some.injEq]
    exact (ok _ _ e).2
  by_cases eq : x = y
  · subst y; exact .inl ⟨x,fun w ne => by simp [put,ne]⟩
  exact .inr ⟨x,y,by simp [put,Ne.symm eq,base,hy],by simp [put,eq,base,hx],
    fun w u v => by simp [put,u,v]⟩

theorem descend (path : ReflTransGen (High B k) p r) (a : Fits B k p f)
    (b : Fits B k r g) : ReflTransGen (Low B k) f g := by
  induction path generalizing g with
  | refl => exact fixed a b
  | tail _ edge ih =>
    obtain ⟨u,v,x,y,step⟩ := bridge edge.1 edge.2.1 edge.2.2.1
    rcases step with rfl|e
    · exact (ih x).trans (fixed y b)
    exact ((ih x).tail ⟨⟨_,x⟩,⟨_,y⟩,e⟩).trans (fixed y b)

variable [Fintype Q]

theorem localize (a : Fits B k p f) (b : Fits B k r g) (e : Edit f g) :
    ReflTransGen (High B k) p r := by
  obtain ⟨x,agree⟩ : ∃ x, ∀ w c, w ≠ x → f w = some c → g w = some c := by
    rcases e with ⟨x,h⟩|⟨x,y,fy,_,h⟩
    · exact ⟨x,fun w c ne eq => (h w ne).symm.trans eq⟩
    exact ⟨x,fun w c ne eq => (h w ne (by rintro rfl; simp [fy] at eq)).symm.trans eq⟩
  let mix := fun (S : Finset Q) q => if q ∈ S ∧ ¬Meets B q x then r q else p q
  have both (S) : Fits B k (mix S) f := by
    refine ⟨fun q => ?_,a.bound,?_⟩
    · unfold mix; split
      · exact b.perm _
      exact a.perm _
    intro w c h q s hw
    unfold mix
    split
    · next t =>
        exact b.ok _ _ (agree w c (fun eq => t.2 ⟨s,hw.trans eq⟩) h) _ _ hw
    exact a.ok _ _ h _ _ hw
  have go (S) : ReflTransGen (High B k) p (mix S) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show mix ∅ = p by ext; simp [mix]]
    | @insert q S _ ih =>
      refine .tail ih ⟨(both S).node,(both _).node,?_,.inl ⟨q,fun i ne => ?_⟩⟩
      · suffices bad B (mix S) (mix (insert q S)) ⊆ holes f from
          (card_le_card this).trans (a.bound.trans (Nat.le_succ _))
        intro w m
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        by_contra no
        obtain ⟨c,eq⟩ := Option.ne_none_iff_exists'.mp no
        exact (mem_filter.mp m).2 ⟨c,(both _).ok w c eq,(both _).ok w c eq⟩
      simp [mix,ne]
  refine .tail (go univ) ⟨(both _).node,b.node,?_,.inr ⟨x,fun i ne => by simp [mix,ne]⟩⟩
  suffices bad B (mix univ) r ⊆ insert x (holes f) from
    (card_le_card this).trans ((card_insert_le _ _).trans (Nat.add_le_add_right a.bound 1))
  intro w m
  by_contra no
  rw [mem_insert,not_or] at no
  obtain ⟨ne,out⟩ := no
  obtain ⟨c,eq⟩ := Option.ne_none_iff_exists'.mp
    (show f w ≠ none from fun z => out (mem_filter.mpr ⟨mem_univ _,z⟩))
  exact (mem_filter.mp m).2 ⟨c,(both _).ok w c eq,b.ok w c (agree w c ne eq)⟩

/-- Arbitrary endpoint witnesses may be specified, even for a stationary path. -/
theorem exactWidth (a : Fits B k p f) (b : Fits B k r g) :
    ReflTransGen (Low B k) f g ↔ ReflTransGen (High B k) p r := by
  refine ⟨fun path => ?_,fun path => descend path a b⟩
  induction path generalizing r with
  | refl =>
    by_cases h : Nonempty W
    · exact localize a b (.inl ⟨h.some,fun _ _ => rfl⟩)
    have eq : p = r := by
      funext q
      exact (h ⟨B q (0,false)⟩).elim
    rw [eq]
  | tail _ edge ih =>
    obtain ⟨s,d⟩ := edge.1
    exact (ih d).trans (localize d b edge.2.2)

omit [Fintype Q] in
/-- For one switch, only rainbows away from this clique need counting.
The eight contacts are charged in full. -/
theorem switch (hp : ∀ i, Injective (p i)) (hr : ∀ i, Injective (r i))
    (q : Q) (same : ∀ i, i ≠ q → p i = r i)
    (le : #((bad B p p).filter fun w => ¬Meets B q w) + 8 ≤ k) :
    High B k p r := by
  let D := ((bad B p p).filter fun w => ¬Meets B q w) ∪ univ.image (B q)
  have bound : #D ≤ k := by
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    simpa [Slot,C] using le
  have sub : bad B p r ⊆ D := by
    intro w m
    by_cases h : Meets B q w
    · obtain ⟨s,eq⟩ := h
      exact mem_union_right _ (mem_image.mpr ⟨s,mem_univ _,eq⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,h⟩)
    rintro ⟨c,u,_⟩
    refine (mem_filter.mp m).2 ⟨c,u,fun i s eq => ?_⟩
    rw [← same i (by rintro rfl; exact h ⟨s,eq⟩)]
    exact u i s eq
  have joint := (card_le_card sub).trans bound
  refine ⟨⟨hp,(card_le_card ?_).trans joint⟩,⟨hr,(card_le_card ?_).trans joint⟩,
    joint.trans (Nat.le_succ _),.inl ⟨q,same⟩⟩
  · intro w m
    exact mem_filter.mpr ⟨mem_univ _,fun ⟨c,u,_⟩ => (mem_filter.mp m).2 ⟨c,u,u⟩⟩
  intro w m
  exact mem_filter.mpr ⟨mem_univ _,fun ⟨c,_,u⟩ => (mem_filter.mp m).2 ⟨c,u,u⟩⟩

end Reopen.Joint
