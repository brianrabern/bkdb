import Chase

/-! Count-preserving insertions for arbitrary solvable degree-list instances.
Compare Bernshteyn and Conley, Equitable colourings of Borel graphs, §4.1. -/
namespace Chase
open SimpleGraph Finset Function Blank
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {B : Board V C} {S H : Finset V} {x : V} {f g : V → C}

theorem Board.Path.mem (p : B.Path g S x f) : x ∈ S := by
  cases p with
  | last => simp
  | slide _ m => exact m

theorem Board.Path.counts (p : B.Path g S x f)
    (plain : ∀ a b t, B.ban a b t = t) (mx : x ∈ H) (sub : S ⊆ H) :
    ∃ t, ∀ b, pop H g b = pop (H.erase x) f b + if t = b then 1 else 0 := by
  induction p with
  | @last a c _ eq =>
    refine ⟨g a,fun b => ?_⟩
    rw [pop_split mx]
    exact congrArg (fun n => n + if g a = b then 1 else 0)
      ((congrArg (fun j => pop (H.erase a) j b) eq.symm).trans (pop_erase _ _))
  | @slide S a y c _ _ e _ put rest ih =>
    have my := rest.mem
    have sy := (erase_subset a S).trans sub
    obtain ⟨t,eq⟩ := ih (sy my) sy
    rw [plain] at put
    exact ⟨t,fun b => (eq b).trans (by rw [← put, pop_slide mx (sy my) e.ne])⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

def Fits (G : SimpleGraph V) (L : V → Finset C) (H : Finset V) (f : V → C) :=
  (∀ a ∈ H, f a ∈ L a) ∧ ∀ a ∈ H, ∀ b ∈ H, G.Adj a b → f a ≠ f b

/-- Isolate uninserted vertices. -/
def stage (G : SimpleGraph V) (H : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ H ∧ b ∈ H
  symm := by constructor; rintro _ _ ⟨e,m,n⟩; exact ⟨e.symm,n,m⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance stageDec : DecidableRel (stage G H).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∈ H ∧ _ ∈ H))

def current (cap : ∀ a, G.degree a ≤ (L a).card) (H : Finset V) : Board V C where
  G := stage G H
  dec := stageDec
  palette := L
  ban := fun _ _ t => t
  symm := fun _ eq => eq.symm
  capacity := by
    intro a
    refine le_trans ?_ (cap a)
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply card_le_card
    intro b mb
    exact (G.mem_neighborFinset _ _).mpr (((stage G H).mem_neighborFinset _ _).mp mb).1

/-- The only global assumption on the lists, besides the degree bound,
is that some proper coloring exists. Start with any proper partial one. -/
theorem dominate (cap : ∀ a, G.degree a ≤ (L a).card)
    (sol : Fits G L univ g) (start : Fits G L H f) :
    ∃ h, Fits G L univ h ∧ ∀ b, pop H f b ≤ pop univ h b := by
  have build (S : Finset V) :
      ∃ h, Fits G L (S ∪ H) h ∧ ∀ b, pop H f b ≤ pop (S ∪ H) h b := by
    induction S using Finset.induction_on with
    | empty => rw [empty_union]; exact ⟨f,start,fun _ => le_rfl⟩
    | @insert x S _ ih =>
      rw [insert_union]
      by_cases mx : x ∈ S ∪ H
      · rwa [insert_eq_of_mem mx]
      obtain ⟨c,ok,lower⟩ := ih
      let D := insert x (S ∪ H)
      let P := current cap D
      let d := fun a => if a ∈ D then c a else g a
      have dx : x ∈ D := mem_insert_self _ _
      have df (a) (ma : a ∈ D) : d a = c a := ite_eq_left ma
      have rem (a) (ma : a ∈ D) (ax : a ≠ x) := (mem_insert.mp ma).resolve_left ax
      have hole : P.Hole x d := by
        constructor
        · intro a ax
          by_cases m : a ∈ D
          · rw [df a m]; exact ok.1 a (rem a m ax)
          have da : d a = g a := ite_eq_right m
          rw [da]; exact sol.1 _ (mem_univ _)
        intro a b ax bx e
        change d b ≠ d a
        rw [df a e.2.1,df b e.2.2]
        exact ok.2 b (rem b e.2.2 bx) a (rem a e.2.1 ax) e.1.symm
      have target : P.Repair D x d g := by
        refine ⟨dx,⟨fun a => sol.1 a (mem_univ _),?_⟩,fun _ m => ite_eq_right m⟩
        exact fun {a b} e => sol.2 b (mem_univ _) a (mem_univ _) e.1.symm
      obtain ⟨T,sub,h,valid,p⟩ := Board.compress hole target
      obtain ⟨t,eq⟩ := p.counts (fun _ _ _ => rfl) dx sub
      refine ⟨h,⟨fun a _ => valid.2.1.1 a,?_⟩,?_⟩
      · intro a ma b mb e
        exact valid.2.1.2 (x := b) (y := a) ⟨e.symm,mb,ma⟩
      intro b
      have same : pop (S ∪ H) d b = pop (S ∪ H) c b := by
        unfold pop
        congr 1
        apply filter_congr
        intro a ma
        rw [df _ (mem_insert_of_mem ma)]
      rw [eq,show D.erase x = S ∪ H from erase_insert mx,same]
      exact (lower b).trans (Nat.le_add_right _ _)
  have h := build univ
  rwa [show univ ∪ H = univ from Finset.ext fun i => by simp] at h

#print axioms Board.Path.counts
#print axioms dominate
end Chase
