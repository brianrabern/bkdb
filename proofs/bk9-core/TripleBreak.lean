import TripleJoin

/-! Translate an abstract chain to a missing path in the original link graph. -/
namespace TripleCuts
open TripleKempe Relation
variable {G R X : Type} (S : System G R)

/-- A change preserving the positions of z is constant as a permutation
on each link component of the old coloring, provided good rows stay good. -/
def Held (z : C) (f g : Coloring G) := ∀ u i, f u i = z ↔ g u i = z
def relative (f g : Coloring G) (u : G) := (f u).symm.trans (g u)

theorem rel_apply (f g : Coloring G) (u : G) (i : C) :
    relative f g u (f u i) = g u i := by simp [relative]

private theorem eq_two (p q : Perm) {x y : C} (ne : x ≠ y)
    (hx : p x = q x) (hy : p y = q y) : p = q := by
  apply Equiv.ext
  intro i
  by_cases ix : i = x
  · exact ix.symm ▸ hx
  by_cases iy : i = y
  · exact iy.symm ▸ hy
  obtain ⟨j,hj⟩ := q.surjective (p i)
  have jx : j ≠ x := by rintro rfl; exact ix (p.injective (hj.symm.trans hx.symm))
  have jy : j ≠ y := by rintro rfl; exact iy (p.injective (hj.symm.trans hy.symm))
  have e : i = j := (show ∀ x y i j : C, x ≠ y → i ≠ x → i ≠ y → j ≠ x → j ≠ y → i = j
    from by decide) _ _ _ _ ne ix iy jx jy
  exact hj.symm.trans (congrArg q e.symm)

theorem same_component {f g : Coloring G} {z : C} (fixed : Held z f g)
    (safe : ∀ r, Good S f r → Good S g r) {u v : G}
    (path : ReflTransGen (Step S f z) u v) : relative f g u = relative f g v := by
  have stay (w : G) : relative f g w z = z :=
    (fixed w ((f w).symm z)).mp ((f w).apply_symm_apply z)
  induction path with
  | refl => rfl
  | tail _ edge ih =>
    apply ih.trans
    obtain ⟨s,link⟩ := edge
    have ok := safe s (avoids_defect S f link)
    obtain ⟨i,j,k,ne,rfl,rfl,eq,nz,hk⟩ := link
    apply eq_two _ _ nz _ ((stay _).trans (stay _).symm)
    have hold (a : C) : read S f s a = z ↔ read S g s a = z := fixed _ _
    have gi : read S g s i ≠ z := mt (hold i).mpr nz
    have gj : read S g s j ≠ z := mt (hold j).mpr (eq ▸ nz)
    have gk := (hold k).mp hk
    have same : read S g s i = read S g s j := by
      by_contra diff
      apply ok
      apply Finite.injective_iff_surjective.mpr
      intro c
      have key : ∀ a b z c : C, a ≠ b → a ≠ z → b ≠ z → a = c ∨ b = c ∨ z = c := by decide
      rcases key _ _ _ c diff gi gj with h|h|h
      · exact ⟨i,h⟩
      · exact ⟨j,h⟩
      exact ⟨k,gk.trans h⟩
    exact (rel_apply f g _ _).trans (same.trans ((rel_apply f g _ _).symm.trans
      (congrArg _ eq.symm)))

def Broken (f : Coloring G) (r : R) := ∃ i j k : C, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  ¬ ReflTransGen (Step S f (read S f r k)) (S.group r i) (S.group r j)

theorem first_repair {f g : Coloring G} {z : C} (fixed : Held z f g)
    (safe : ∀ r, Good S f r → Good S g r) {r : R}
    (bad : ¬ Good S f r) (ok : Good S g r) : Broken S f r := by
  classical
  have inj : Function.Injective (read S f r) := not_not.mp bad
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective inj z
  unfold Good Function.Injective at ok
  push Not at ok
  obtain ⟨i,j,e,ne⟩ := ok
  have hold (a : C) : read S f r a = z ↔ read S g r a = z := fixed _ _
  have ik : i ≠ k := by
    rintro rfl
    exact ne (inj (hk.trans ((hold j).mpr (e.symm.trans ((hold _).mp hk))).symm))
  have jk : j ≠ k := by
    rintro rfl
    exact ne (inj (((hold i).mpr (e.trans ((hold _).mp hk))).trans hk.symm))
  refine ⟨i,j,k,ne,ik,jk,?_⟩
  rw [hk]
  intro conn
  have same := same_component S fixed safe conn
  have h : relative f g (S.group r i) (read S f r i) =
      relative f g (S.group r j) (read S f r j) :=
    (rel_apply _ _ _ _).trans (e.trans (rel_apply _ _ _ _).symm)
  rw [same] at h
  exact ne (inj ((relative f g _).injective h))

/-- Before the first repair all three readings of r remain distinct. -/
def Before (r : R) (f : Coloring G) :=
  (∀ s, s ≠ r → Good S f s) ∧ ¬ Good S f r

def Advance (r : R) (f g : Coloring G) :=
  Before S r f ∧ Before S r g ∧ ∃ z, Held z f g

/-- Each batch can use a union of components. Consecutive batches
must hold different colors. -/
inductive Alternating (r : R) (f : Coloring G) : Coloring G → Option C → Prop
  | nil : Alternating r f f none
  | step {g h last z} : Alternating r f g last → Before S r g → Before S r h →
      last ≠ some z → Held z g h → Alternating r f h (some z)

theorem compress {r : R} {f g} (path : ReflTransGen (Advance S r) f g) :
    ∃ last, Alternating S r f g last := by
  induction path with
  | refl => exact ⟨none,.nil⟩
  | tail _ e ih =>
    obtain ⟨prev,seq⟩ := ih
    obtain ⟨a,b,z,h⟩ := e
    by_cases eq : prev = some z
    · subst prev
      cases seq with
      | step shorter pre _ ne k =>
        exact ⟨_,shorter.step pre b ne (fun w i => (k w i).trans (h w i))⟩
    exact ⟨_,seq.step a b eq h⟩

/-- The board represents the good rows only. The hypotheses say that
its ports read the actual triangle colors, and all retained rows are good. -/
theorem break_from_split (r : R) (A : Board X) (tree : Split A)
    (port : G → C → X) (decode : Paint X → Coloring G)
    (reads : ∀ f, A.ok f → ∀ w i, decode f w i = f (port w i))
    (sound : ∀ f, A.ok f → ∀ s, s ≠ r → Good S (decode f) s)
    (i j : C) (ne : i ≠ j)
    (apart : A.apart (port (S.group r i) (S.port r i)) (port (S.group r j) (S.port r j)))
    (si : A.spare (port (S.group r i) (S.port r i)))
    (sj : A.spare (port (S.group r j) (S.port r j)))
    (f : Paint X) (hf : A.ok f) (bad : ¬ Good S (decode f) r) :
    ∃ h last, Alternating S r (decode f) h last ∧ Before S r h ∧ Broken S h r := by
  classical
  obtain ⟨g,hg,path,e⟩ := escape A tree hf apart si sj
  have ok : Good S (decode g) r := by
    intro inj
    apply ne
    apply inj
    unfold TripleKempe.read
    rw [reads g hg,reads g hg,e]
  clear e hg
  suffices (∃ k, ReflTransGen (Advance S r) (decode f) k ∧ Before S r k ∧ Broken S k r) ∨
      (ReflTransGen (Advance S r) (decode f) (decode g) ∧ Before S r (decode g)) by
    obtain ⟨k,path,pre,broke⟩ := this.resolve_right (fun h => h.2.2 ok)
    obtain ⟨last,alt⟩ := compress S path
    exact ⟨k,last,alt,pre,broke⟩
  clear ok
  induction path with
  | refl => exact .inr ⟨.refl,sound _ hf,bad⟩
  | @tail v w _ edge prev =>
    rcases prev with done|⟨reach,before⟩
    · exact .inl done
    obtain ⟨hv,hw,t,ht⟩ := edge
    have fix : Held t (decode v) (decode w) := by
      intro u k
      rw [reads v hv,reads w hw]
      exact ht _
    by_cases good : Good S (decode w) r
    · have safe : ∀ s, Good S (decode v) s → Good S (decode w) s := by
        intro s _
        by_cases eq : s = r
        · exact eq.symm ▸ good
        exact sound w hw s eq
      exact .inl ⟨_,reach,before,first_repair S fix safe before.2 good⟩
    have after : Before S r (decode w) := ⟨sound _ hw,good⟩
    exact .inr ⟨reach.tail ⟨before,after,t,fix⟩,after⟩

#print axioms same_component
#print axioms break_from_split
end TripleCuts
