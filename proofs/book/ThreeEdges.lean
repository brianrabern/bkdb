import Std

/-!
Independent checks for Three edges are not enough.  Only Std is used.

An arrow relation is admissible when it has simultaneous, distinct records in some
allowed position.  The graph-specific availability and retention of the records
are mathematical inputs.  The optimization works over all such relations at once.
-/
namespace ThreeEdges

abbrev Rel (V : Type) := V → V → Prop
variable {V : Type}

def Link (p : List V) (x y : V) : Prop :=
  ∃ a b, p = a ++ x :: y :: b

def Arrows (loops : List V) (paths : List (List V)) : Rel V :=
  fun x y => (x = y ∧ x ∈ loops) ∨ ∃ p ∈ paths, Link p x y

def Score (paths : List (List V)) :=
  (paths.map (fun p => p.length * p.length)).sum

def Covers (slots loops : List V) (paths : List (List V)) :=
  (loops ++ paths.flatten).Perm slots

/-- We may overwrite the arrow out of a, leaving any subset of the other arrows. -/
def Can (valid : Rel V → Prop) (old : Rel V) (a b : V) :=
  ∀ new : Rel V, (∀ x y, new x y → (x = a ∧ y = b) ∨ (x ≠ a ∧ old x y)) → valid new

private theorem prepend {x y a : V} {p : List V} (h : Link p x y) :
    Link (a :: p) x y := by
  obtain ⟨s,t,rfl⟩ := h
  exact ⟨a :: s,t,rfl⟩

private theorem strip {a b x y : V} {p : List V} (h : Link (a :: b :: p) x y) :
    (x = a ∧ y = b) ∨ Link (b :: p) x y := by
  obtain ⟨s,t,h⟩ := h
  cases s with
  | nil => simp at h; exact .inl ⟨h.1.symm,h.2.1.symm⟩
  | cons u s => exact .inr ⟨s,t,(List.cons.inj h).2⟩

private theorem source {x y : V} {l : List V} {ps : List (List V)}
    (h : Arrows l ps x y) : x ∈ l ++ ps.flatten := by
  rw [List.mem_append]
  rcases h with h | ⟨p,hp,s,t,rfl⟩
  · exact .inl h.2
  · exact .inr (List.mem_flatten.mpr ⟨_,hp,by simp⟩)

private theorem score_bound (ps : List (List V)) :
    Score ps ≤ ps.flatten.length * ps.flatten.length := by
  induction ps with
  | nil => simp [Score]
  | cons p ps ih =>
    simp only [Score, List.map_cons, List.sum_cons, List.flatten_cons,
      List.length_append, Nat.add_mul, Nat.mul_add] at *
    omega

private theorem maximum {A : Type} (P : A → Prop) (f : A → Nat)
    (init : ∃ x, P x) (n : Nat) (bound : ∀ x, P x → f x ≤ n) :
    ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := init
    exact ⟨x,hx,fun y hy => Nat.le_trans (bound y hy) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases h : ∃ x, P x ∧ f x = n+1
    · obtain ⟨x,hx,hf⟩ := h
      exact ⟨x,hx,fun y hy => hf.symm ▸ bound y hy⟩
    · apply ih
      intro x hx
      have b := bound x hx
      have ne : f x ≠ n+1 := fun e => h ⟨x,hx,e⟩
      omega

private theorem improve (r s : Nat) (h : r ≤ s) :
    (r+1)*(r+1) + (s+1)*(s+1) < r*r + (s+1+1)*(s+1+1) := by
  simp only [Nat.mul_succ, Nat.succ_mul]
  omega

private theorem extend {valid : Rel V → Prop} {l slots : List V}
    {ps qs : List (List V)} {a b : V} {p q : List V}
    (nd : slots.Nodup) (cov : Covers slots l ps)
    (perm : ps.Perm ((a :: p) :: (b :: q) :: qs))
    (can : Can valid (Arrows l ps) a b) :
    Covers slots l (p :: (a :: b :: q) :: qs) ∧
    valid (Arrows l (p :: (a :: b :: q) :: qs)) := by
  have all := (perm.flatten.append_left l).symm.trans cov
  simp only [List.flatten_cons,List.cons_append] at all
  have free : a ∉ l ++ (p ++ b :: (q ++ qs.flatten)) := by
    exact (List.nodup_cons.mp (List.perm_middle.nodup (all.symm.nodup nd))).1
  constructor
  · unfold Covers
    simp only [List.flatten_cons,List.cons_append]
    exact (List.perm_middle.append_left l).trans all
  apply can
  intro x y h
  have keep (hh : Arrows l (p :: (b :: q) :: qs) x y) :
      x ≠ a ∧ Arrows l ps x y := by
    have mem := source hh
    simp only [List.flatten_cons,List.cons_append] at mem
    refine ⟨fun e => free (e ▸ mem), ?_⟩
    rcases hh with loop | ⟨z,hz,link⟩
    · exact Or.inl loop
    rcases List.mem_cons.mp hz with rfl | rest
    · exact Or.inr ⟨_,perm.mem_iff.mpr (.head _),prepend link⟩
    · exact Or.inr ⟨_,perm.mem_iff.mpr (.tail _ rest),link⟩
  rcases h with loop | ⟨z,hz,link⟩
  · exact Or.inr (keep (.inl loop))
  simp only [List.mem_cons] at hz
  rcases hz with rfl | rfl | rest
  · exact Or.inr (keep (.inr ⟨_,.head _,link⟩))
  · rcases strip link with first | tail
    · exact .inl first
    · exact Or.inr (keep (.inr ⟨_,.tail _ (.head _),tail⟩))
  · exact Or.inr (keep (.inr ⟨_,.tail _ (.tail _ rest),link⟩))

private theorem close {valid : Rel V → Prop} {l slots : List V}
    {ps qs : List (List V)} {a : V} {p : List V}
    (nd : slots.Nodup) (cov : Covers slots l ps)
    (perm : ps.Perm ((a :: p) :: qs))
    (can : Can valid (Arrows l ps) a a) :
    Covers slots (a :: l) (p :: qs) ∧ valid (Arrows (a :: l) (p :: qs)) := by
  have all := (perm.flatten.append_left l).symm.trans cov
  simp only [List.flatten_cons,List.cons_append] at all
  have new := List.perm_middle.symm.trans all
  constructor
  · exact new
  apply can
  intro x y h
  have keep (hh : Arrows l (p :: qs) x y) :
      x ≠ a ∧ Arrows l ps x y := by
    have free := (List.nodup_cons.mp (new.symm.nodup nd)).1
    have mem := source hh
    rw [List.flatten_cons] at mem
    refine ⟨fun e => free (e ▸ mem), ?_⟩
    rcases hh with loop | ⟨z,hz,link⟩
    · exact .inl loop
    rcases List.mem_cons.mp hz with rfl | rest
    · exact .inr ⟨_,perm.mem_iff.mpr (.head _),prepend link⟩
    · exact .inr ⟨_,perm.mem_iff.mpr (.tail _ rest),link⟩
  rcases h with ⟨rfl,h⟩ | h
  · rcases List.mem_cons.mp h with rfl | hx
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (keep (.inl ⟨rfl,hx⟩))
  · exact .inr (keep (.inr h))

/-- In some admissible diagram no two path starts allow both overwrites.
    The two starts may coincide. Empty paths are ignored. -/
theorem separation (slots : List V) (nd : slots.Nodup) (valid : Rel V → Prop)
    (empty : valid (fun _ _ => False)) :
    ∃ l ps, Covers slots l ps ∧ valid (Arrows l ps) ∧
      ∀ a b p q, a :: p ∈ ps → b :: q ∈ ps →
        Can valid (Arrows l ps) a b → Can valid (Arrows l ps) b a → False := by
  classical
  let D := List V × List (List V)
  let good (d : D) := Covers slots d.1 d.2 ∧ valid (Arrows d.1 d.2)
  have init : ∃ d, good d := by
    let ps := slots.map (fun v => [v])
    have eq : ps.flatten = slots := by
      unfold ps
      clear nd good ps
      induction slots with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons,List.flatten_cons,ih]; rfl
    have zero : Arrows [] ps = fun _ _ => False := by
      funext x y
      apply propext
      refine ⟨?_, False.elim⟩
      rintro (⟨_,h⟩ | ⟨p,h,s,t,e⟩)
      · cases h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      have f := congrArg List.length e
      simp at f
      omega
    refine ⟨([],ps),?_,zero.symm ▸ empty⟩
    simp [Covers, eq]
  have size (d : D) (h : good d) : d.1.length + d.2.flatten.length = slots.length := by
    simpa using h.1.length_eq
  obtain ⟨d,hd,best⟩ := maximum good (fun d => d.1.length) init slots.length
    (fun d h => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (size d h)))
  obtain ⟨⟨l,ps⟩,⟨⟨cov,ok⟩,loops⟩,opt⟩ := maximum
    (fun e => good e ∧ e.1.length = d.1.length) (fun e => Score e.2)
    ⟨d,hd,rfl⟩ (slots.length * slots.length) (by
      intro e h
      have z := size e h.1
      exact Nat.le_trans (score_bound _) (Nat.mul_le_mul (by omega) (by omega)))
  change l.length = d.1.length at loops
  refine ⟨l,ps,cov,ok,?_⟩
  have grow {a b : V} {p q : List V} {qs : List (List V)}
      (perm : ps.Perm ((a :: p) :: (b :: q) :: qs))
      (le : p.length ≤ q.length) (can : Can valid (Arrows l ps) a b) : False := by
    have hh := extend nd cov perm can
    have noninc : Score (p :: (a :: b :: q) :: qs) ≤ Score ps :=
      opt (_,_) ⟨hh,loops⟩
    have eq : Score ps = Score ((a :: p) :: (b :: q) :: qs) :=
      (perm.map _).sum_nat
    rw [eq] at noninc
    simp only [Score,List.map_cons,List.sum_cons,List.length_cons] at noninc
    have h := improve _ _ le
    omega
  intro a b p q ha hb ab ba
  have perm := List.perm_cons_erase ha
  by_cases same : a = b
  · subst b
    have h := close nd cov perm ab
    have le : (a :: l).length ≤ d.1.length := best (_,_) h
    rw [List.length_cons] at le
    omega
  have rest := (List.mem_cons.mp (perm.mem_iff.mp hb)).resolve_left
    (fun e => same (List.cons.inj e).1.symm)
  have both := perm.trans ((List.perm_cons_erase rest).cons _)
  rcases Nat.le_total p.length q.length with le | le
  · exact grow both le ab
  · exact grow (both.trans (.swap _ _ _)) le ba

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
