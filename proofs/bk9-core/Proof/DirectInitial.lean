import DirectPlan

/-! # XIV §4. Preparing stars or reserving the opposite triangle. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B R : Finset V} {q y p z d e : V} {f : Frame G A q y} {g : Frame G B p z}

def Spoiled (f : Frame G A q y) (R : Finset V) (c : V → ℕ) :=
  ∀ h, (∀ x ∈ R, h x = c x) → (f.E q).image h ≠ (f.E f.w).image h

def Pending (f : Frame G A q y) (_g : Frame G B p z) (R : Finset V) (c : V → ℕ) :=
  Spoiled f R c ∨ (f.E q ⊆ R ∧ ∃ r ∈ B, r ∈ f.E f.w ∧ r ∉ R)

def Initial (f : Frame G A q y) (a : f.Basic) (R : Finset V) (c : V → ℕ) :=
  R ⊆ f.test a.s a.v ∧ a.pair ⊆ R ∧ c a.s = c a.v

structure Demand (f : Frame G A q y) (g : Frame G B p z) (d : V) : Prop where
  diff : f.E q ≠ f.E f.w
  left : ∀ x ∈ A, ∃ v ∈ f.B, ¬ G.Adj x v
  root : d ∈ f.E q
  old : d ∈ outer f g
  pay : 2 ≤ degIn G (tips4 q y p z) d
  clean : ∀ s ∈ A, ¬ G.Adj s d
  alternatives : f.E f.w ⊆ outer f g ∨ (f.E q ⊆ outer f g ∧ ∃ r ∈ B, r ∈ f.E f.w)

/-- First choose the reservation, then the opposite prescribed row. -/
theorem select (m : Minimum G) (ld : ∀ x ∈ A, ∃ v ∈ f.B, ¬ G.Adj x v) (k : Prop) (plan : k → Demand f g d) :
    ∃ X : Finset V, ∃ r : V, X ⊆ outer f g ∧ (¬k → X = ∅) ∧
      (∀ t : V, ∃ a : f.Basic, a.s ≠ t ∧ Bill f g a d X) ∧
      ∀ R c, outer f g ⊆ R → (∀ u ∈ X, c d ≠ c u) → (r ∈ B → r ∉ R) →
        k → Pending f g R c := by
  classical
  have plain (t : V) : ∃ a : f.Basic, a.s ≠ t ∧ Bill f g a d ∅ := by
    obtain ⟨s,hs,ne,_⟩ := spare f.triangle.card_eq t t
    obtain ⟨v,hv,e⟩ := ld s hs
    exact ⟨⟨s,v,hs,hv,e⟩,ne,empty_subset _,by simp,by simp,by simp⟩
  by_cases on : k
  · have h := plan on
    rcases h.alternatives with star|⟨old,r,i,j⟩
    · refine ⟨f.E f.w,q,star,fun no => (no on).elim,?_,?_⟩
      · intro t
        obtain ⟨v,hv,miss⟩ := f.misses m h.left h.diff h.root
        obtain ⟨s,hs,ne,sv⟩ := f.spare_cross m h.left hv t
        refine ⟨⟨s,v,hs,hv,sv⟩,ne,Subset.refl _,by rw [f.pair _ f.other]; exact h.pay,?_,
          (f.pair _ f.other).le⟩
        intro _ bad
        obtain ⟨_,a,ai,e⟩ := mem_nb.mp bad
        change a ∈ ({s,v} : Finset V) at ai
        simp only [mem_insert,mem_singleton] at ai
        rcases ai with rfl|rfl
        · exact h.clean _ hs e
        exact miss e.symm
      intro R c sub ne _ _
      left
      intro a keep eq
      have l := mem_image_of_mem a h.root
      rw [eq] at l
      obtain ⟨u,i,e⟩ := mem_image.mp l
      rw [keep _ (sub (star i)),keep _ (sub h.old)] at e
      exact ne u i e.symm
    exact ⟨∅,r,empty_subset _,fun _ => rfl,plain,fun _ _ sub _ skip _ =>
      .inr ⟨old.trans sub,r,i,j,skip i⟩⟩
  exact ⟨∅,q,empty_subset _,fun _ => rfl,plain,fun _ _ _ _ _ h => (on h).elim⟩

theorem start (m : Minimum G) (dis : Disjoint f.block g.block)
    (ld : ∀ x ∈ A, ∃ v ∈ f.B, ¬ G.Adj x v)
    (rd : ∀ x ∈ B, ∃ v ∈ g.B, ¬ G.Adj x v)
    (k : Prop) (one : Demand f g d) (two : k → Demand g f e)
    (cl : d = e ∨ G.Adj d e) (ne : k → d ≠ e) :
    ∃ (R : Finset V) (c : V → ℕ) (a : f.Basic) (b : g.Basic), outer f g ⊆ R ∧
      Good G c R ∧ Initial f a R c ∧ Initial g b R c ∧ Pending f g R c ∧
      (k → Pending g f R c) := by
  obtain ⟨X,x,ox,_,make,win⟩ := select m ld True (fun _ => one)
  obtain ⟨Y,u,oy,off,make',win'⟩ := select m rd k two
  obtain ⟨a,au,l⟩ := make u
  obtain ⟨b,bx,r⟩ := make' x
  obtain ⟨c,h,gc,fa,gb⟩ := begin_pair m dis a b l r cl
    (fun eq => .inr (off fun j => ne j eq))
  let R := outer f g ∪ a.pair ∪ b.pair
  have old : outer f g ⊆ R := subset_union_left.trans subset_union_left
  have ai : a.pair ⊆ R := subset_union_right.trans subset_union_left
  have bi : b.pair ⊆ R := subset_union_right
  have fst : R ⊆ f.test a.s a.v := union_subset
    (union_subset (inter_subset_left.trans subset_union_left) subset_union_right)
    (fun _ i => mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp dis (b.sub i)⟩))
  have snd : R ⊆ g.test b.s b.v := union_subset (union_subset
    (inter_subset_right.trans subset_union_left) (fun _ i =>
      mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp dis (a.sub i)⟩))) subset_union_right
  refine ⟨R,c,a,b,old,h,⟨fst,ai,fa⟩,⟨snd,bi,gb⟩,win _ _ old ?_ ?_ trivial,
    win' _ _ (by rw [show outer g f = outer f g from inter_comm ..]; exact old) ?_ ?_⟩
  · intro v i
    have dj := one.old
    have k := ox i
    have no : d ≠ v := fun e => disjoint_left.mp (f.exterior m one.diff).1 one.root (e.symm ▸ l.sub i)
    exact gc.2 _ dj _ k (.inr ⟨no,.inl (.inl ⟨rfl,i⟩)⟩)
  · intro i j
    exact (g.keep b.hs b.hv).2 x i bx.symm (snd j)
  · intro v i
    have on : k := by_contra fun e => by simp [off e] at i
    have k : v ∈ outer f g := mem_inter.mpr (mem_inter.mp (oy i)).symm
    have no : e ≠ v := fun h => disjoint_left.mp (g.exterior m (two on).diff).1
      (two on).root (h.symm ▸ r.sub i)
    exact gc.2 _ (mem_inter.mpr (mem_inter.mp (two on).old).symm) _ k
      (.inr ⟨no,.inr (.inl ⟨rfl,i⟩)⟩)
  · intro i j
    exact (f.keep a.hs a.hv).2 u i au.symm (fst j)

end BK9.V3.Direct
