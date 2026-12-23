import Std

/-!
Two balanced orientations for the residual terminal-pair multigraph.
Standalone Lean 4, no Mathlib. Ordered pairs point from first to second.
Parallel edges are counted with multiplicity, loops count twice in degree.
-/

namespace BKOrientation

abbrev Graph (V : Type) := List (V × V)
variable {V : Type} [DecidableEq V] {g h k : Graph V} {a b c : V}

def incoming (g : Graph V) (v : V) := (g.map Prod.snd).count v
def outgoing (g : Graph V) (v : V) := (g.map Prod.fst).count v
def deg (g : Graph V) (v : V) := incoming g v + outgoing g v
def mult (g : Graph V) (u v : V) := g.count (u,v) + g.count (v,u)

structure Orients (g h : Graph V) : Prop where
  edges : ∀ u v, mult g u v = mult h u v
  degree : ∀ v, deg g v = deg h v

def Balanced (g : Graph V) := ∀ v,
  incoming g v ≤ outgoing g v + 1 ∧ outgoing g v ≤ incoming g v + 1

theorem Orients.trans (p : Orients g h) (q : Orients h k) : Orients g k :=
  ⟨fun u v => (p.edges u v).trans (q.edges u v), fun v => (p.degree v).trans (q.degree v)⟩

theorem permOrient (p : g.Perm h) : Orients g h :=
  ⟨fun u v => by simp only [mult, p.count_eq], fun v => by
    simp only [deg, incoming, outgoing, (p.map Prod.fst).count_eq, (p.map Prod.snd).count_eq]⟩

theorem permBalance (p : g.Perm h) (q : Balanced g) : Balanced h := by
  intro v
  simpa only [incoming, outgoing, (p.map Prod.fst).count_eq, (p.map Prod.snd).count_eq] using q v

theorem Orients.add (p : Orients g h) (a b : V) :
    Orients ((a,b)::g) ((a,b)::h) := by
  constructor
  · intro u v
    have := p.edges u v
    unfold mult at *
    simp only [List.count_cons]
    omega
  · intro v
    have := p.degree v
    unfold deg incoming outgoing at *
    simp only [List.map_cons, List.count_cons]
    omega

theorem reverseOne (a b : V) (g : Graph V) : Orients ((a,b)::g) ((b,a)::g) := by
  constructor
  · intro u v
    simp only [mult, List.count_cons, beq_iff_eq, Prod.mk.injEq]
    simp only [and_comm]
    omega
  · intro v
    simp only [deg, incoming, outgoing, List.map_cons, List.count_cons]
    omega

theorem unsplice (p : Orients ((a,c)::g) ((a,c)::h)) (q : Balanced ((a,c)::h)) (b : V) :
    Orients ((a,b)::(b,c)::g) ((a,b)::(b,c)::h) ∧ Balanced ((a,b)::(b,c)::h) := by
  have r : Orients g h := by
    constructor
    · intro u v
      have := p.edges u v
      simp only [mult, List.count_cons] at *
      omega
    · intro v
      have := p.degree v
      simp only [deg, incoming, outgoing, List.map_cons, List.count_cons] at *
      omega
  refine ⟨(r.add b c).add a b, fun v => ?_⟩
  have := q v
  simp only [incoming, outgoing, List.map_cons, List.count_cons] at *
  omega

theorem balance (g : Graph V) : ∃ h, Orients g h ∧ Balanced h := by
  match g with
  | [] => exact ⟨[], permOrient (.refl _), fun v => by simp [incoming, outgoing]⟩
  | (b,c)::es =>
    by_cases touch : ∃ a, (a,b) ∈ es ∨ (b,a) ∈ es
    · obtain ⟨a,hit⟩ := touch
      obtain ⟨tail,eq,p⟩ : ∃ tail : Graph V, es.length = tail.length + 1 ∧
          Orients es ((a,b)::tail) := by
        rcases hit with h | h
        · exact ⟨_, (List.perm_cons_erase h).length_eq, permOrient (List.perm_cons_erase h)⟩
        · exact ⟨_, (List.perm_cons_erase h).length_eq,
            (permOrient (List.perm_cons_erase h)).trans (reverseOne ..)⟩
      have start := (p.add b c).trans (permOrient (.swap (a,b) (b,c) tail))
      obtain ⟨out,dir,bal⟩ := balance ((a,c)::tail)
      have mem : (a,c) ∈ out ∨ (c,a) ∈ out := by
        have e := dir.edges a c
        simp only [mult, List.count_cons, BEq.rfl, ↓reduceIte] at e
        rw [← List.count_pos_iff, ← List.count_pos_iff]
        omega
      rcases mem with f | f
      · have w := List.perm_cons_erase f
        obtain ⟨r,t⟩ := unsplice (dir.trans (permOrient w)) (permBalance w bal) b
        exact ⟨_, start.trans r, t⟩
      · have w := List.perm_cons_erase f
        have rev := (reverseOne c a tail).trans (dir.trans (permOrient w))
        obtain ⟨r,t⟩ := unsplice rev (permBalance w bal) b
        have step := (reverseOne a b ((b,c)::tail)).trans ((reverseOne b c tail).add b a)
        exact ⟨_, start.trans (step.trans ((permOrient (.swap (c,b) (b,a) tail)).trans r)), t⟩
    · obtain ⟨out,dir,bal⟩ := balance es
      have zero : deg es b = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro h
        apply touch
        unfold deg incoming outgoing at h
        have nz : 0 < (es.map Prod.snd).count b ∨ 0 < (es.map Prod.fst).count b := by omega
        rcases nz with h | h
        · obtain ⟨⟨a,d⟩,m,rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp h)
          exact ⟨a,.inl m⟩
        · obtain ⟨⟨d,a⟩,m,rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp h)
          exact ⟨a,.inr m⟩
      rw [dir.degree] at zero
      by_cases le : incoming out c ≤ outgoing out c
      · refine ⟨_,dir.add b c,fun v => ?_⟩
        have := bal v
        by_cases h : b = v <;> by_cases k : c = v <;>
          simp [deg, incoming, outgoing, h, k] at * <;> omega
      · refine ⟨_,(dir.add b c).trans (reverseOne ..),fun v => ?_⟩
        have := bal v
        by_cases h : b = v <;> by_cases k : c = v <;>
          simp [deg, incoming, outgoing, h, k] at * <;> omega
termination_by g.length
decreasing_by all_goals simp_all <;> omega

inductive Kind where
  | ordinary | rich | exceptional
deriving DecidableEq

open Kind

def priority (kind : V → Kind) (e : V × V) : Bool :=
  decide (kind e.1 = rich ∧ kind e.2 = exceptional)

def Fits (kind : V → Kind) (g : Graph V) (slots : V → Nat) : Prop :=
  ∀ v, match kind v with
    | ordinary => deg g v ≤ 2 * slots v
    | rich => deg g v ≤ 4 ∧ 3 ≤ slots v
    | exceptional => deg g v ≤ 4 ∧ (0 < deg g v → 1 ≤ slots v)

/-- At an exceptional node protect every incoming edge from a rich node.
One other incoming edge may be left unprotected. -/
def Good (kind : V → Kind) (h : Graph V) (slots : V → Nat) : Prop :=
  ∀ v, incoming h v ≤ slots v + (if kind v = exceptional then 1 else 0) ∧
    incoming (h.filter (priority kind)) v ≤ slots v

theorem joinOrient (p : Orients g h) (k : Graph V) : Orients (g ++ k) (h ++ k) := by
  constructor
  · intro u v
    have := p.edges u v
    simp only [mult, List.count_append] at *
    omega
  · intro v
    have := p.degree v
    simp only [deg, incoming, outgoing, List.map_append, List.count_append] at *
    omega

theorem in_append (g h : Graph V) (v : V) :
    incoming (g ++ h) v = incoming g v + incoming h v := by
  simp [incoming]

theorem in_filter (g : Graph V) (f : V × V → Bool) (v : V) :
    incoming (g.filter f) v ≤ incoming g v := by
  have eq := ((List.filter_append_perm f g).map Prod.snd).count_eq v
  simp only [List.map_append, List.count_append] at eq
  unfold incoming
  omega

/-- The only edges that can change on the second pass go from rich to
exceptional nodes on the first pass. -/
theorem twoPass (g : Graph V) (kind : V → Kind) (slots : V → Nat)
    (fit : Fits kind g slots) : ∃ h, Orients g h ∧ Good kind h slots := by
  obtain ⟨first,dirs,bal⟩ := balance g
  let p := priority kind
  let sub := first.filter p
  let rest := first.filter (fun e => !p e)
  have perm : (sub ++ rest).Perm first := List.filter_append_perm p first
  obtain ⟨second,change,bal'⟩ := balance sub
  refine ⟨second ++ rest,
    (dirs.trans (permOrient perm.symm)).trans (joinOrient change rest), ?_⟩
  have clean : rest.filter p = [] := by
    simp [rest, List.filter_filter]
  intro v
  have inc : incoming sub v + incoming rest v = incoming first v := by
    rw [← in_append]
    exact (perm.map Prod.snd).count_eq v
  have out : outgoing sub v ≤ outgoing first v := by
    have := (perm.map Prod.fst).count_eq v
    simp only [List.map_append, List.count_append] at this
    unfold outgoing
    omega
  have src (ne : kind v ≠ rich) : outgoing sub v = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨⟨a,b⟩,m,eq⟩ := List.mem_map.mp (List.count_pos_iff.mp h)
    exact ne (eq ▸ (of_decide_eq_true (List.mem_filter.mp m).2).1)
  have dst (ne : kind v ≠ exceptional) : incoming sub v = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨⟨a,b⟩,m,eq⟩ := List.mem_map.mp (List.count_pos_iff.mp h)
    exact ne (eq ▸ (of_decide_eq_true (List.mem_filter.mp m).2).2)
  have b := bal v
  have b' := bal' v
  have d := dirs.degree v
  have d' := change.degree v
  have lim := fit v
  change _ ∧ incoming ((second ++ rest).filter p) v ≤ slots v
  rw [in_append, List.filter_append, clean, List.append_nil]
  have le := in_filter second p v
  unfold deg at d d' lim
  cases hv : kind v with
  | ordinary =>
    have := src (by simp [hv])
    have := dst (by simp [hv])
    simp [hv] at lim ⊢
    omega
  | rich =>
    have := dst (by simp [hv])
    simp [hv] at lim ⊢
    omega
  | exceptional =>
    have := src (by simp [hv])
    simp [hv] at lim ⊢
    omega

end BKOrientation

#print axioms BKOrientation.twoPass

namespace BKOrientation

/-- Weights of occupied candidates are x :: others, and the list free
records the weights of the off-side candidates of the same node. -/
def load (t : Nat) (xs : List Nat) := (xs.filter (fun x => decide (t ≤ x))).length

theorem full_load {xs : List Nat} {t : Nat} (h : ∀ x ∈ xs, t ≤ x) :
    load t xs = xs.length := by
  unfold load
  rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (h x hx))]

/-- At a local minimum a high cannot cost two. A positive-cost high
uses the one unit of exceptional slack and every other occupant costs
zero, including low occupants. This statement needs no persistence of
the witness across exchanges. -/
theorem exchange {x : Nat} {others free : List Nat} {exc : Bool}
    (positive : load 1 (x :: others ++ free) ≤ free.length + (if exc then 1 else 0))
    (priority : load 2 (x :: others ++ free) ≤ free.length)
    (stable : ∀ y ∈ free, x ≤ y) :
    x < 2 ∧ (0 < x → exc = true ∧ ∀ y ∈ others, y = 0) := by
  constructor
  · apply Classical.byContradiction; intro h
    have hx : 2 ≤ x := by omega
    have f := full_load (t := 2) (xs := free) (fun y hy => Nat.le_trans hx (stable y hy))
    unfold load at f priority
    simp [List.filter_append, hx, f] at priority
    omega
  · intro hx
    have pos : 1 ≤ x := hx
    have f := full_load (t := 1) (xs := free) (fun y hy => Nat.le_trans pos (stable y hy))
    unfold load at f positive
    simp [List.filter_append, pos, f] at positive
    have e : exc = true := by split at positive <;> first | assumption | omega
    refine ⟨e, fun y hy => ?_⟩
    apply Classical.byContradiction; intro ne
    have mem : y ∈ others.filter (fun z => decide (1 ≤ z)) :=
      List.mem_filter.mpr ⟨hy, decide_eq_true (by omega)⟩
    have h := List.length_pos_of_mem mem
    simp only [e, ↓reduceIte] at positive
    omega

end BKOrientation

#print axioms BKOrientation.exchange
