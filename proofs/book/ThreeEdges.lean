import Std

/-!
# Greedy separation, the count, and first return

An arrow relation is admissible if some board position realizes its records
simultaneously. Only the arrows are fixed. Their realizing position may change.
-/
namespace ThreeEdges

abbrev Rel (V : Type) := V → V → Prop
variable {V : Type}

/-- Overwrite the arrow out of a and retain any subset of the other arrows. -/
def Can (valid : Rel V → Prop) (old : Rel V) (a b : V) :=
  ∀ new : Rel V, (∀ x y, new x y → (x = a ∧ y = b) ∨ (x ≠ a ∧ old x y)) → valid new

variable {valid : Rel V → Prop} {R S : Rel V} {a b : V}

/-- A later overwrite was available earlier: discard the intervening arrows. -/
private theorem earlier (sub : ∀ x y, R x y → S x y) (h : Can valid S a b) :
    Can valid R a b :=
  fun T keep => h T (fun x y e => (keep x y e).imp_right (fun p => ⟨p.1,sub x y p.2⟩))

private def Fresh (R : Rel V) (a : V) := ∀ y, ¬ R a y

private def Settled (valid : Rel V → Prop) (R : Rel V) (xs : List V) :=
  ∀ a ∈ xs, ∀ b ∈ xs, (∀ c, ¬ R c a) → (∀ c, ¬ R c b) →
    Can valid R a b → Can valid R b a → False

/-- Take loops while possible, then build paths one at a time. The first
remaining place is the head of the current path. Every other place is
unused. Each step removes one place from consideration. -/
private theorem greedy (n : Nat) (xs : List V) (nd : xs.Nodup) (len : xs.length ≤ n)
    (ok : valid R) (tail : ∀ a ∈ xs.tail, Fresh R a)
    (phase : (∀ a ∈ xs, Fresh R a) ∨ (∀ a ∈ xs, ¬ Can valid R a a)) :
    ∃ S, valid S ∧ (∀ x y, R x y → S x y) ∧ Settled valid S xs := by
  classical
  induction n generalizing xs R with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨R,ok,fun _ _ h => h,by simp [Settled,this]⟩
  | succ n ih =>
    -- An arrow into b settles b. Keep its source first if it is still in play.
    have draw (a b : V) (ys : List V) (perm : xs.Perm (b :: ys))
        (fresh : Fresh R a) (can : Can valid R a b)
        (rest : ∀ c ∈ ys.tail, c ≠ a ∧ Fresh R c)
        (next : (∀ c ∈ ys, c ≠ a ∧ Fresh R c) ∨ (∀ c ∈ xs, ¬ Can valid R c c)) :
        ∃ S, valid S ∧ (∀ x y, R x y → S x y) ∧ Settled valid S xs := by
      let T : Rel V := fun x y => (x = a ∧ y = b) ∨ R x y
      have good : valid T := can T fun x y e =>
        e.imp_right fun h => ⟨fun eq => fresh y (eq ▸ h),h⟩
      have unused (c) (h : c ≠ a ∧ Fresh R c) : Fresh T c :=
        fun y e => e.elim (fun f => h.1 f.1) (h.2 y)
      have step : ∀ x y, R x y → T x y := fun _ _ h => .inr h
      have size := perm.length_eq
      simp only [List.length_cons] at size
      obtain ⟨S,v,sub,done⟩ := ih ys (List.nodup_cons.mp (perm.nodup nd)).2
        (by omega) good (fun c hc => unused c (rest c hc))
        (next.imp (fun h c hc => unused c (h c hc)) fun h c hc t =>
          h c (perm.mem_iff.mpr (.tail _ hc)) (earlier step t))
      have keep (c) (hc : c ∈ xs) (free : ∀ x, ¬ S x c) : c ∈ ys :=
        (List.mem_cons.mp (perm.mem_iff.mp hc)).resolve_left
          (fun eq => free a (sub a c (.inl ⟨rfl,eq⟩)))
      exact ⟨S,v,fun x y h => sub x y (step x y h),fun c hc d hd fc fd =>
        done c (keep c hc fc) d (keep d hd fd) fc fd⟩
    by_cases loop : ∃ a ∈ xs, Can valid R a a
    · obtain ⟨a,ha,can⟩ := loop
      have all := phase.resolve_right (fun no => no a ha can)
      have perm := List.perm_cons_erase ha
      have f (c) (hc : c ∈ xs.erase a) : c ≠ a ∧ Fresh R c :=
        ⟨fun eq => (List.nodup_cons.mp (perm.nodup nd)).1 (eq ▸ hc),
         all c (List.mem_of_mem_erase hc)⟩
      exact draw a a _ perm (all a ha) can (fun c h => f c (List.mem_of_mem_tail h)) (.inl f)
    have no (a) (h : a ∈ xs) (t : Can valid R a a) := loop ⟨a,h,t⟩
    cases xs with
    | nil => exact ⟨R,ok,fun _ _ h => h,by simp [Settled]⟩
    | cons b ys =>
      simp only [List.tail_cons] at tail
      by_cases ext : ∃ a ∈ ys, Can valid R a b
      · obtain ⟨a,ha,can⟩ := ext
        have perm := List.perm_cons_erase ha
        refine draw a b _ (perm.cons _) (tail a ha) can ?_ (.inr no)
        intro c hc
        have free := (List.nodup_cons.mp (perm.nodup (List.nodup_cons.mp nd).2)).1
        exact ⟨fun eq => free (eq ▸ hc),tail c (List.mem_of_mem_erase hc)⟩
      -- Stop this path. No later head can point to b, even after an overwrite.
      obtain ⟨S,v,sub,done⟩ := ih ys (List.nodup_cons.mp nd).2 (by simpa using len)
        ok (fun c hc => tail c (List.mem_of_mem_tail hc)) (.inl tail)
      have stop (c) (hc : c ∈ b :: ys) (t : Can valid S c b) : False := by
        rcases List.mem_cons.mp hc with rfl | h
        · exact no _ (.head _) (earlier sub t)
        · exact ext ⟨c,h,earlier sub t⟩
      refine ⟨S,v,sub,?_⟩
      intro c hc d hd fc fd cd dc
      exact done c ((List.mem_cons.mp hc).resolve_left (fun e => stop d hd (e ▸ dc)))
        d ((List.mem_cons.mp hd).resolve_left (fun e => stop c hc (e ▸ cd))) fc fd cd dc

/-- No pair of places without incoming arrows admits both overwrites.
The two places may coincide. -/
theorem separation (slots : List V) (nd : slots.Nodup) (valid : Rel V → Prop)
    (empty : valid (fun _ _ => False)) :
    ∃ R, valid R ∧ ∀ a ∈ slots, ∀ b ∈ slots, (∀ c, ¬ R c a) → (∀ c, ¬ R c b) →
      Can valid R a b → Can valid R b a → False := by
  obtain ⟨R,v,_,done⟩ := greedy slots.length slots nd (Nat.le_refl _) empty
    (fun _ _ _ h => h) (.inl (fun _ _ _ h => h))
  exact ⟨R,v,done⟩

/-- The kernel and density inequalities force every low to be counted. -/
theorem no_uncovered (H b n t lows d q : Nat)
    (large : 3 ≤ H) (collisions : d ≤ 2*b)
    (count : lows + d = 2*H + 3*b + q)
    (density : lows ≤ H + 2*b + n + 2)
    (kernel : 5*n + 4*b + 3*t + d < 2*(n+b+t) + lows)
    (triple : H = 3 → b ≤ 2 → t = 1) : q = 0 := by
  omega


/-- For a row, old neighbours still in A and new neighbours outside A
    are disjoint subsets of its ordinary neighbours at first return. -/
private theorem disjoint_count (U : List V) (A old new W : V → Bool)
    (stays : ∀ w, old w = true → A w = true ∧ W w = true)
    (inside : ∀ w, new w = true → W w = true) :
    U.countP old + U.countP (fun w => new w && !A w) ≤ U.countP W := by
  induction U with
  | nil => simp
  | cons w U ih =>
    have h₁ := stays w
    have h₂ := inside w
    simp only [List.countP_cons]
    cases a : A w <;> cases b : old w <;> cases c : new w <;> cases d : W w <;>
      simp_all <;> omega

/-- Equation (2). U enumerates the vertices, S the nonempty intersection,
    A is the old witness minus the departure x. The predicate old v w is
    adjacency in J restricted to A, new is adjacency in K, W is current
    ordinary adjacency, lost marks old neighbours of x, and slack marks
    the old releasable lows. No relation between the two witnesses beyond
    the stated embeddings and degree bound is needed. -/
theorem first_return (U S : List V) (A slack lost : V → Bool)
    (old new W : V → V → Bool)
    (stays : ∀ v ∈ S, ∀ w, old v w = true → A w = true ∧ W v w = true)
    (inside : ∀ v ∈ S, ∀ w, new v w = true → W v w = true)
    (degree : ∀ v ∈ S, U.countP (W v) ≤ U.countP (old v) +
      (if lost v then 1 else 0) + (if slack v then 1 else 0)) :
    (S.map (fun v => U.countP (fun w => new v w && !A w))).sum ≤
      S.countP slack + S.countP lost := by
  induction S with
  | nil => simp
  | cons v S ih =>
    have row := disjoint_count U A (old v) (new v) (W v) (stays v (.head _)) (inside v (.head _))
    have lim := degree v (.head _)
    have tail := ih (fun a ha => stays a (.tail _ ha))
      (fun a ha => inside a (.tail _ ha)) (fun a ha => degree a (.tail _ ha))
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    omega

#print axioms separation
#print axioms no_uncovered
#print axioms first_return
end ThreeEdges
