import TripleKempe

/-! Kempe exchanges across a cut of at most two good rows. -/
namespace TripleCuts
open Relation
abbrev C := TripleKempe.C
abbrev Perm := Equiv.Perm C
abbrev Paint (X : Type) := X → C
variable {X Y : Type}

def Fix (z : C) (f g : Paint X) := ∀ x, f x = z ↔ g x = z
def Near (f g : Paint X) := ∃ z, Fix z f g
def Path (P : Paint X → Prop) :=
  ReflTransGen (fun f g => P f ∧ P g ∧ Near f g)

def Clear (a b : Option C) : Prop := ∀ z, a = some z → b ≠ some z

theorem Clear.symm {a b} (h : Clear a b) : Clear b a :=
  fun z hb ha => h z ha hb

theorem Clear.map {a b} (h : Clear a b) (p : Perm) :
    Clear (a.map p) (b.map p) := by
  intro z ha hb
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨j,hj,e⟩ := Option.map_eq_some_iff.mp hb
  exact h i hi (hj.trans (congrArg some (p.injective e)))

/-- The three reflections. Any square of the permutation board excludes
just one of them. -/
def reflAt (z : C) : Perm :=
  if z = 0 then Equiv.swap 1 2 else if z = 1 then Equiv.swap 0 2 else Equiv.swap 0 1

theorem reflection (z : C) : reflAt z z = z := by revert z; decide

private theorem unique (i j x : C) (h : reflAt i x = reflAt j x) : i = j := by
  revert i j x; decide

private theorem hit (a b : Option C) :
    ∃ i : C, ∀ j, j ≠ i → Clear a (b.map (reflAt j)) := by
  by_cases h : ∃ i, ¬ Clear a (b.map (reflAt i))
  · obtain ⟨i,hi⟩ := h
    unfold Clear at hi
    push Not at hi
    obtain ⟨z,ha,hb⟩ := hi
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hb
    refine ⟨i,fun j ne y hy eq => ?_⟩
    rw [ha] at hy
    cases hy
    rw [hx,Option.map_some] at eq
    exact ne (unique _ _ _ (Option.some.inj eq))
  push Not at h
  exact ⟨0,fun j _ => h j⟩

theorem avoid (a b d e : Option C) :
    ∃ i, Clear a (b.map (reflAt i)) ∧ Clear d (e.map (reflAt i)) := by
  obtain ⟨j,hj⟩ := hit a b
  obtain ⟨k,hk⟩ := hit d e
  obtain ⟨i,ij,ik⟩ := (show ∀ j k : C, ∃ i, i ≠ j ∧ i ≠ k from by decide) j k
  exact ⟨i,hj i ij,hk i ik⟩

theorem meets (p : Perm) (h : ¬ ∃ i, p i = i) (z : C) :
    ∃ i, reflAt z i = p i := by
  have key : ∀ a b c z : C, a ≠ 0 → b ≠ 1 → c ≠ 2 → a ≠ b → a ≠ c → b ≠ c →
      reflAt z 0 = a ∨ reflAt z 1 = b ∨ reflAt z 2 = c := by decide
  push Not at h
  rcases key _ _ _ z (h 0) (h 1) (h 2) (p.injective.ne (by decide : (0:C) ≠ 1))
    (p.injective.ne (by decide : (0:C) ≠ 2)) (p.injective.ne (by decide : (1:C) ≠ 2)) with e|e|e
  · exact ⟨0,e⟩
  · exact ⟨1,e⟩
  exact ⟨2,e⟩

/-- One forbidden square can be avoided while prescribing any other square. -/
theorem prescribe {x y : C} {a b : Option C} (ok : a = some x → b ≠ some y) :
    ∃ p : Perm, p y = x ∧ Clear a (b.map p) := by
  let q := Equiv.swap y x
  have qy : q y = x := Equiv.swap_apply_left _ _
  by_cases h : Clear a (b.map q)
  · exact ⟨q,qy,h⟩
  unfold Clear at h
  push Not at h
  obtain ⟨i,ha,hb⟩ := h
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hb
  have nj : j ≠ y := by
    intro e
    subst j
    rw [qy] at ha
    exact ok ha hj
  refine ⟨(reflAt y).trans q,by simp [reflection,qy],?_⟩
  intro z hz eq
  rw [ha] at hz
  cases hz
  rw [hj,Option.map_some] at eq
  exact nj ((show ∀ i j : C, reflAt i j = j → j = i from by decide)
      _ _ (q.injective (Option.some.inj eq)))

def Stable (z : C) (a b : Option C) :=
  ∀ i j, a = some i → b = some j → (i = z ↔ j = z)

private theorem complete {z : C} {a a' : Option C} (h : Stable z a a') :
    ∃ i j : C, (i = z ↔ j = z) ∧ (∀ k, a = some k → k = i) ∧
      (∀ k, a' = some k → k = j) := by
  cases a with
  | none =>
    cases a' with
    | none => exact ⟨z,z,by simp⟩
    | some j => exact ⟨j,j,by simp⟩
  | some i =>
    cases a' with
    | none => exact ⟨i,i,by simp⟩
    | some j => exact ⟨i,j,h i j rfl rfl,by simp⟩

/-- Choose an image for one passive color which disables one square on
both sides of a move, and leaves the other square avoidable. -/
theorem sync (z : C) {a a' d d' : Option C} (b e : Option C)
    (ha : Stable z a a') (hd : Stable z d d') :
    ∃ p q : Perm, Fix z p q ∧ Clear a (b.map p) ∧ Clear d (e.map p) ∧
        Clear a' (b.map q) ∧ Clear d' (e.map q) := by
  obtain ⟨i,j,ij,ai,aj⟩ := complete ha
  obtain ⟨k,l,kl,dk,dl⟩ := complete hd
  have choose : ∃ y, (a = some z → b ≠ some y) ∧ (a' = some z → b ≠ some y) ∧
      (d = some z → e ≠ some y) ∧ (d' = some z → e ≠ some y) ∧
      (i = z ∨ b = some y ∨ k = z ∨ e = some y ∨ b = none ∨ e = none) := by
    by_cases h : i = z ∨ k = z
    · obtain ⟨y,hb,he⟩ := (show ∀ b e : Option C, ∃ y, b ≠ some y ∧ e ≠ some y
        from by
          intro s t
          obtain ⟨i,h1,h2⟩ := (show ∀ a b : C, ∃ i, a ≠ i ∧ b ≠ i from by decide)
            (s.getD 0) (t.getD 0)
          exact ⟨i,fun k => h1 (by rw [k]; rfl),fun k => h2 (by rw [k]; rfl)⟩) b e
      exact ⟨y,fun _ => hb,fun _ => hb,fun _ => he,fun _ => he,by tauto⟩
    cases b with
    | none => exact ⟨z,by grind⟩
    | some y => exact ⟨y,by grind⟩
  obtain ⟨y,az,az',dz,dz',pick⟩ := choose
  have find {u v : Option C} {m n : C} (um : ∀ t, u = some t → t = m)
      (vn : ∀ t, v = some t → t = n) (uz : u = some z → b ≠ some y)
      (vz : v = some z → e ≠ some y)
      (off : m = z ∨ b = some y ∨ n = z ∨ e = some y ∨ b = none ∨ e = none) :
      ∃ p : Perm, p y = z ∧ Clear u (b.map p) ∧ Clear v (e.map p) := by
    have auto {s t : Option C} {o : C} (hs : ∀ w, s = some w → w = o)
        (ht : s = some z → t ≠ some y)
        (yes : o = z ∨ t = some y ∨ t = none) (p : Perm) (py : p y = z) :
        Clear s (t.map p) := by
      intro w hw eq
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp eq
      have := hs _ hw
      have px : p x = z := by grind
      exact ht (hw.trans (congrArg some px)) (hx.trans (congrArg some
        (p.injective (px.trans py.symm))))
    by_cases first : m = z ∨ b = some y ∨ b = none
    · obtain ⟨p,py,h⟩ := prescribe vz
      exact ⟨p,py,auto um uz first p py,h⟩
    obtain ⟨p,py,h⟩ := prescribe uz
    exact ⟨p,py,h,auto vn vz (by grind) p py⟩
  obtain ⟨p,py,pa,pd⟩ := find ai dk az dz pick
  obtain ⟨q,qy,qa,qd⟩ := find aj dl az' dz' (by grind)
  refine ⟨p,q,?_,pa,pd,qa,qd⟩
  intro t
  exact ⟨fun h => (congrArg q (p.injective (h.trans py.symm))).trans qy,
    fun h => (congrArg p (q.injective (h.trans qy.symm))).trans py⟩

def line (a d i b e j : C) :=
  (a = d ∧ a = i ∧ b ≠ e ∧ b ≠ j ∧ e ≠ j) ∨
  (b = e ∧ b = j ∧ a ≠ d ∧ a ≠ i ∧ d ≠ i)

private theorem hit_unique {a b d e i j : C}
    (block : ∀ p : Perm, a = p b ∨ d = p e ∨ i = p j)
    (q : Perm) (ha : a = q b) (hd : d = q e) : False := by
  -- If two squares appear together in one permutation, swapping its
  -- images by either three-cycle misses both squares.
  let s : Perm := (Equiv.swap (0:C) 1).trans (Equiv.swap 1 2)
  have miss (x : C) : x ≠ s x ∧ x ≠ s.symm x ∧ s x ≠ s.symm x := by
    revert x
    decide
  have f := block (q.trans s)
  have g := block (q.trans s.symm)
  simp only [Equiv.trans_apply,ha,hd] at f g
  have u := (f.resolve_left (miss _).1).resolve_left (miss _).1
  have v := (g.resolve_left (miss _).2.1).resolve_left (miss _).2.1
  exact (miss _).2.2 (u.symm.trans v)

private theorem meet_square {a b d e i j : C}
    (block : ∀ p : Perm, a = p b ∨ d = p e ∨ i = p j) :
    (a = d ∧ b ≠ e) ∨ (b = e ∧ a ≠ d) := by
  let p := Equiv.swap b a
  have pa : p b = a := Equiv.swap_apply_left _ _
  by_cases ad : a = d
  · exact .inl ⟨ad,fun be => hit_unique block p pa.symm (by rw [← ad,← be,pa])⟩
  by_cases be : b = e
  · exact .inr ⟨be,ad⟩
  have ne : a ≠ p e := fun h => be (p.injective (pa.trans h))
  exfalso
  apply hit_unique block (p.trans (Equiv.swap (p e) d))
  · rw [Equiv.trans_apply,pa,Equiv.swap_apply_of_ne_of_ne ne ad]
  rw [Equiv.trans_apply,Equiv.swap_apply_left]

theorem three_squares {a b d e i j : C}
    (block : ∀ p : Perm, a = p b ∨ d = p e ∨ i = p j) : line a d i b e j := by
  have u := meet_square block
  have v := meet_square (a := a) (b := b) (d := i) (e := j) (i := d) (j := e)
    (fun p => (block p).imp_right Or.symm)
  have w := meet_square (a := d) (b := e) (d := i) (e := j) (i := a) (j := b)
    (fun p => by have := block p; tauto)
  unfold line
  grind

end TripleCuts
