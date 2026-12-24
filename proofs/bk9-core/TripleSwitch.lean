import TripleKempe

/-!
Moving a fixed color at one triangle. All component switches in its
original fiber can be tested together by a signed walk criterion.
-/
namespace TripleKempe
variable {G R : Type*}

abbrev Signs (G : Type*) := G → G → Bool → Prop
def Solves (E : Signs G) (x : G → Bool) :=
  ∀ ⦃u v b⦄, E u v b → (x u ^^ x v) = b

inductive Walk (E : Signs G) : G → G → Bool → Prop
  | nil (u) : Walk E u u false
  | snoc {u v w a b} : Walk E u v a → E v w b → Walk E u w (a ^^ b)

def Balanced (E : Signs G) := ∀ u, ¬ Walk E u u true
def Reversible (E : Signs G) := ∀ ⦃u v b⦄, E u v b → E v u b

variable {E : Signs G} {u v w : G} {a b : Bool}

theorem Walk.value (h : Walk E u v a) {x} (ok : Solves E x) : (x u ^^ x v) = a := by
  induction h with
  | nil => simp
  | @snoc v w a b _ hb ih =>
    rw [← ih, ← ok hb]
    cases x u <;> cases x v <;> cases x w <;> rfl

theorem Walk.join (h : Walk E u v a) (k : Walk E v w b) : Walk E u w (a ^^ b) := by
  induction k with
  | nil => simpa
  | snoc _ he ih => simpa [Bool.xor_assoc] using ih.snoc he

theorem Walk.back (rev : Reversible E) (h : Walk E u v a) : Walk E v u a := by
  induction h with
  | nil => exact .nil _
  | @snoc v w a b _ he ih =>
    simpa [Bool.xor_comm b a] using ((Walk.nil w).snoc (rev he)).join ih

/-- One arbitrary root in each component suffices, even for infinite systems. -/
theorem signs_iff (rev : Reversible E) : (∃ x, Solves E x) ↔ Balanced E := by
  classical
  constructor
  · rintro ⟨x,h⟩ u k
    simpa using k.value h
  intro bal
  let reach (v u : G) := ∃ a, Walk E u v a
  have existsRoot (v : G) : ∃ u, reach v u := ⟨v,false,.nil _⟩
  let root (v : G) := Classical.choose (existsRoot v)
  have eqroot {u v b} (h : E u v b) : root u = root v := by
    have eq : reach u = reach v := by
      funext w
      apply propext
      constructor
      · rintro ⟨a,p⟩
        exact ⟨_,p.snoc h⟩
      · rintro ⟨a,p⟩
        exact ⟨_,p.snoc (rev h)⟩
    have same (p q : G → Prop) (hp : ∃ i, p i) (hq : ∃ i, q i) (e : p = q) :
        Classical.choose hp = Classical.choose hq := by subst q; rfl
    exact same _ _ (existsRoot u) (existsRoot v) eq
  have path (v : G) : ∃ a, Walk E (root v) v a := Classical.choose_spec (existsRoot v)
  choose x hx using path
  refine ⟨x,?_⟩
  intro u v b h
  have p := (hx u).snoc h
  rw [eqroot h] at p
  have q := p.join ((hx v).back rev)
  have bad := bal (root v)
  revert q
  cases x u <;> cases x v <;> cases b <;> simp [bad]

/-- Normalize the fixed color to 2. A true bit interchanges 0 and 1. -/
def spin (b : Bool) : Equiv.Perm C := if b then Equiv.swap 0 1 else Equiv.refl C
def flip (f : Coloring G) (x : G → Bool) : Coloring G := fun u => (f u).trans (spin (x u))

private theorem spin_two (b : Bool) (i : C) : spin b i = 2 ↔ i = 2 := by
  revert b i
  decide

private theorem spin_eq (i j : C) (a b : Bool) (hi : i ≠ 2) (hj : j ≠ 2) :
    spin a i = spin b j ↔ (a ^^ b) = decide (i ≠ j) := by
  revert i j a b
  decide

variable (S : System G R) (f : Coloring G)

/-- A demand is an edge of the parity graph with its row and sign retained. -/
def Demand (r : R) : Signs G := fun u v b =>
  ∃ i j k, i ≠ j ∧ S.group r i = u ∧ S.group r j = v ∧
    read S f r i ≠ 2 ∧ read S f r j ≠ 2 ∧ read S f r k = 2 ∧
    decide (read S f r i ≠ read S f r j) = b

theorem demand_rev (r : R) : Reversible (Demand S f r) := by
  rintro _ _ _ ⟨i,j,k,ne,rfl,rfl,hi,hj,hk,rfl⟩
  exact ⟨j,i,k,ne.symm,rfl,rfl,hj,hi,hk,by simp only [ne_comm (a := read S f r j)]⟩

private theorem good_pair (r : R) {i j k : C} (ij : i ≠ j)
    (hi : read S f r i ≠ 2) (hj : read S f r j ≠ 2) (hk : read S f r k = 2)
    (ok : Good S f r) : read S f r i = read S f r j := by
  have ik : i ≠ k := by rintro rfl; contradiction
  have jk : j ≠ k := by rintro rfl; contradiction
  have all (a : C) : a = i ∨ a = j ∨ a = k := by
    revert a
    exact (show ∀ i j k : C, i ≠ j → i ≠ k → j ≠ k → ∀ a, a = i ∨ a = j ∨ a = k
      from by decide) i j k ij ik jk
  by_contra h
  apply ok
  intro a b eq
  rcases all a with rfl|rfl|rfl <;> rcases all b with rfl|rfl|rfl <;> grind

theorem good_flip_iff (r : R) (x : G → Bool) :
    Good S (flip f x) r ↔ Solves (Demand S f r) x := by
  have two (i : C) : read S (flip f x) r i = 2 ↔ read S f r i = 2 :=
    spin_two _ _
  constructor
  · rintro ok _ _ _ ⟨i,j,k,ne,rfl,rfl,hi,hj,hk,rfl⟩
    exact (spin_eq _ _ _ _ hi hj).mp (good_pair S _ r ne (mt (two i).mp hi)
      (mt (two j).mp hj) ((two k).mpr hk) ok)
  intro sol bad
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective bad 2
  obtain ⟨i,j,ij,ik,jk⟩ := (show ∀ k : C, ∃ i j : C, i ≠ j ∧ i ≠ k ∧ j ≠ k
      from by decide) k
  have hi : read S f r i ≠ 2 := fun e => ik (bad (((two i).mpr e).trans hk.symm))
  have hj : read S f r j ≠ 2 := fun e => jk (bad (((two j).mpr e).trans hk.symm))
  exact ij (bad ((spin_eq _ _ _ _ hi hj).mpr
    (sol ⟨i,j,k,ij,rfl,rfl,hi,hj,(two k).mp hk,rfl⟩)))

def demands : Signs G := fun u v b => ∃ s, Demand S f s u v b

/-- All switches within a fixed placement of color 2. -/
theorem flip_iff : (∃ x, ∀ s, Good S (flip f x) s) ↔ Balanced (demands S f) := by
  have rev : Reversible (demands S f) := by
    rintro _ _ _ ⟨s,h⟩
    exact ⟨s,demand_rev S f s h⟩
  rw [← signs_iff rev]
  constructor
  · rintro ⟨x,ok⟩
    refine ⟨x,?_⟩
    rintro _ _ _ ⟨s,h⟩
    exact (good_flip_iff S f s x).mp (ok s) h
  rintro ⟨x,h⟩
  exact ⟨x,fun s => (good_flip_iff S f s x).mpr fun _ _ _ he => h ⟨s,he⟩⟩

noncomputable def turn (w : G) (c : C) : Coloring G := by
  classical
  exact fun u => if u = w then (f u).trans (Equiv.swap c 2) else f u

/-- Try the port currently colored 0 at the chosen triangle w. -/
noncomputable def move (w : G) := turn f w 0

def trial (r : R) (w : G) : Signs G := fun u v b =>
  (∃ s, s ≠ r ∧ Demand S f s u v b) ∨ demands S (move f w) u v b

theorem trial_rev (r : R) (w : G) : Reversible (trial S f r w) := by
  rintro _ _ _ (⟨s,ne,h⟩|⟨s,h⟩)
  · exact .inl ⟨s,ne,demand_rev S f s h⟩
  exact .inr ⟨s,demand_rev S _ s h⟩

theorem trial_iff (r : R) (w : G) :
    Balanced (trial S f r w) ↔ ∃ x,
      (∀ s, s ≠ r → Good S (flip f x) s) ∧ ∀ s, Good S (flip (move f w) x) s := by
  have rev := trial_rev S f r w
  rw [← signs_iff rev]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,fun s ne => (good_flip_iff S f s x).mpr fun _ _ _ e => h (.inl ⟨s,ne,e⟩),
      fun s => (good_flip_iff S _ s x).mpr fun _ _ _ e => h (.inr ⟨s,e⟩)⟩
  rintro ⟨x,h,k⟩
  refine ⟨x,?_⟩
  rintro _ _ _ (⟨s,ne,e⟩|⟨s,e⟩)
  · exact (good_flip_iff S _ s x).mp (h s ne) e
  exact (good_flip_iff S _ s x).mp (k s) e

private theorem move_read {w : G} {r : R} {i : C} (x : G → Bool)
    (hi : S.group r i ≠ w) :
    read S (flip (move f w) x) r i = read S (flip f x) r i := by
  simp [read,flip,move,turn,hi]

/-- A successful move isolates w in the graph for the untouched color. -/
theorem isolates (w : G) (x : G → Bool) (ok : ∀ s, Good S (flip (move f w) x) s)
    (v : G) : ¬ Step S (flip f x) (spin (x w) 1) w v := by
  rintro ⟨s,i,j,k,ne,hi,hj,eq,nz,hk⟩
  have ik : i ≠ k := by rintro rfl; contradiction
  have jk : j ≠ k := by rintro rfl; exact nz (eq.trans hk)
  have mj := move_read S f (w := w) (r := s) (i := j) x
    (fun e => ne (S.distinct s (hi.trans e.symm)))
  have mk := move_read S f (w := w) (r := s) (i := k) x
    (fun e => ik (S.distinct s (hi.trans e.symm)))
  have hzero : read S (flip f x) s i = spin (x w) (read S f s i) := by
    simp [read,flip,hi]
  have mi : read S (flip (move f w) x) s i =
      spin (x w) (Equiv.swap 0 2 (read S f s i)) := by
    simp [read,flip,move,turn,hi]
  apply ok s
  apply Finite.injective_iff_surjective.mpr
  intro c
  obtain ⟨d,rfl⟩ := (spin (x w)).surjective c
  have h : read S f s i ≠ 1 := fun e => nz (hzero.trans (congrArg _ e))
  have all : d = Equiv.swap 0 2 (read S f s i) ∨ d = read S f s i ∨ d = 1 :=
    (show ∀ a b : C, a ≠ 1 → b = Equiv.swap 0 2 a ∨ b = a ∨ b = 1 from by decide)
      _ _ h
  rcases all with rfl|rfl|rfl
  · exact ⟨i,mi⟩
  · exact ⟨j,mj.trans (eq.symm.trans hzero)⟩
  · exact ⟨k,mk.trans hk⟩

def SamePair (u v i j : G) := (u = i ∧ v = j) ∨ (u = j ∧ v = i)
def Thin (E : Signs G) : Prop :=
  ∀ ⦃u v i j k l⦄, E u v true → E i j true → E k l true →
    SamePair u v i j ∨ SamePair u v k l ∨ SamePair i j k l

def Joined (E : Signs G) := Relation.ReflTransGen (fun u v => E u v false)

theorem Joined.back (rev : Reversible E) (h : Joined E u v) : Joined E v u := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact (Relation.ReflTransGen.single (rev he)).trans ih

theorem Joined.chain (h : Joined E u v) (k : Joined E v w) : Joined E u w := h.trans k

/-- With at most two negative edges, an odd circuit exists exactly when
one negative edge is closed by positive edges alone. -/
theorem two_repairs (rev : Reversible E) (thin : Thin E) :
    (∃ x, Solves E x) ↔ ∀ ⦃u v⦄, E u v true → ¬ Joined E u v := by
  classical
  constructor
  · rintro ⟨x,ok⟩ u v he h
    have eq : x u = x v := by
      clear he
      induction h with
      | refl => rfl
      | tail _ h ih =>
        have := ok h
        simp at this
        exact ih.trans this
    have := ok he
    simp [eq] at this
  intro free
  have cut (s t : G) {i j : G} (e : E i j false) :
      (Joined E s i ∨ Joined E t i) ↔ (Joined E s j ∨ Joined E t j) :=
    ⟨fun h => h.imp (fun a => a.tail e) (fun a => a.tail e),
     fun h => h.imp (fun a => a.tail (rev e)) (fun a => a.tail (rev e))⟩
  have solve (s t : G)
      (cross : ∀ i j, E i j true →
        ¬ ((Joined E s i ∨ Joined E t i) ↔ (Joined E s j ∨ Joined E t j))) :
      ∃ x, Solves E x := by
    refine ⟨fun i => decide (Joined E s i ∨ Joined E t i),?_⟩
    intro i j b e
    cases b
    · simp [cut s t e]
    · have := cross i j e
      by_cases p : Joined E s i ∨ Joined E t i
      · have q : ¬ (Joined E s j ∨ Joined E t j) := fun q => this (iff_of_true p q)
        simp [p,q]
      have q : Joined E s j ∨ Joined E t j := by tauto
      simp [p,q]
  by_cases neg : ∃ u v, E u v true
  · obtain ⟨u,v,h⟩ := neg
    by_cases second : ∃ i j, E i j true ∧ ¬ Joined E u i ∧ ¬ Joined E u j
    · obtain ⟨i,j,k,ui,uj⟩ := second
      have chooseSide : ∃ s, (s = i ∨ s = j) ∧ ¬ Joined E s v := by
        by_cases p : Joined E i v
        · exact ⟨j,.inr rfl,fun q => free k (p.chain (q.back rev))⟩
        exact ⟨i,.inl rfl,p⟩
      obtain ⟨s,hs,sv⟩ := chooseSide
      have hu : Joined E u u := .refl
      have hi : Joined E i i := .refl
      have hj : Joined E j j := .refl
      have uv := free h
      have ij := free k
      have ji : ¬ Joined E j i := fun q => ij (q.back rev)
      apply solve u s
      intro m n e
      have d := thin h k e
      unfold SamePair at d
      grind
    apply solve u u
    intro i j e
    have both : ¬ (Joined E u i ∧ Joined E u j) :=
      fun p => free e ((p.1.back rev).chain p.2)
    have neither : ¬ (¬ Joined E u i ∧ ¬ Joined E u j) :=
      fun p => second ⟨i,j,e,p⟩
    tauto
  refine ⟨fun _ => false,?_⟩
  intro i j b e
  cases b
  · rfl
  exact (neg ⟨i,j,e⟩).elim

theorem one_pair {r : R} {i j : G} (h : Demand S f r u v true)
    (k : Demand S f r i j true) : SamePair u v i j := by
  obtain ⟨a,b,c,ab,rfl,rfl,ha,hb,hc,_⟩ := h
  obtain ⟨d,e,g,de,rfl,rfl,hd,he,_⟩ := k
  have ac : a ≠ c := by rintro rfl; contradiction
  have bc : b ≠ c := by rintro rfl; contradiction
  have dc : d ≠ c := by rintro rfl; contradiction
  have ec : e ≠ c := by rintro rfl; contradiction
  have two {x : C} (hx : x ≠ c) : x = a ∨ x = b :=
    (show ∀ a b c x : C, a ≠ b → a ≠ c → b ≠ c → x ≠ c → x = a ∨ x = b
      from by decide) _ _ _ _ ab ac bc hx
  have := two dc
  have := two ec
  unfold SamePair
  grind

theorem neg_bad {r : R} (h : Demand S f r u v true) : ¬ Good S f r := by
  rintro ok
  obtain ⟨i,j,k,ne,_,_,hi,hj,hk,h⟩ := h
  simp [good_pair S f r ne hi hj hk ok] at h

def AtMostTwo (p : R → Prop) : Prop :=
  ∀ ⦃r s t⦄, p r → p s → p t → r = s ∨ r = t ∨ s = t

theorem few_defects (few : AtMostTwo fun r => ¬ Good S f r) : Thin (demands S f) := by
  rintro u v i j k l ⟨r,h⟩ ⟨s,g⟩ ⟨t,e⟩
  rcases few (neg_bad S f h) (neg_bad S f g) (neg_bad S f e) with rfl|rfl|rfl
  · exact .inl (one_pair S f h g)
  · exact .inr (.inl (one_pair S f h e))
  · exact .inr (.inr (one_pair S f g e))

theorem positive_iff {u v : G} : demands S f u v false ↔ Step S f 2 u v := by
  constructor
  · rintro ⟨s,i,j,k,ne,hi,hj,ni,nj,hk,e⟩
    simp at e
    exact ⟨s,i,j,k,ne,hi,hj,e,ni,hk⟩
  rintro ⟨s,i,j,k,ne,hi,hj,e,ni,hk⟩
  exact ⟨s,i,j,k,ne,hi,hj,ni,e ▸ ni,hk,by simp [e]⟩

/-- Either one of the two rainbow rows is already locked by good rows,
or fixing color 2 and switching components repairs both simultaneously. -/
theorem repair_iff (few : AtMostTwo fun r => ¬ Good S f r) :
    (∃ x, ∀ s, Good S (flip f x) s) ↔
    ∀ ⦃s u v⦄, Demand S f s u v true → ¬ Relation.ReflTransGen (Step S f 2) u v := by
  have rev : Reversible (demands S f) := by
    rintro _ _ _ ⟨s,h⟩
    exact ⟨s,demand_rev S f s h⟩
  rw [flip_iff, ← signs_iff rev, two_repairs rev (few_defects S f few)]
  have eq : Joined (demands S f) = Relation.ReflTransGen (Step S f 2) := by
    unfold Joined
    rw [show (fun u v => demands S f u v false) = Step S f 2 from
      funext fun u => funext fun v => propext (positive_iff S f)]
  rw [eq]
  exact ⟨fun h _ _ _ e => h ⟨_,e⟩,fun h _ _ ⟨_,e⟩ => h e⟩

def Uses (w : G) (c : C) (s : R) := ∃ i, S.group s i = w ∧ read S f s i = c
def Limited := ∀ w p, AtMostTwo fun s => ∃ i, S.group s i = w ∧ S.port s i = p

theorem limited_uses (cap : Limited S) (w : G) (c : C) : AtMostTwo (Uses S f w c) := by
  have get {r} (h : Uses S f w c r) : ∃ i, S.group r i = w ∧ S.port r i = (f w).symm c := by
    obtain ⟨i,hi,e⟩ := h
    unfold read at e
    rw [hi] at e
    exact ⟨i,hi,by rw [← e,Equiv.symm_apply_apply]⟩
  exact fun _ _ _ hr hs ht => cap w _ (get hr) (get hs) (get ht)

private theorem stays {w : G} {s : R} {i : C} (c : C) (h : S.group s i ≠ w) :
    read S (turn f w c) s i = read S f s i := by simp [read,turn,h]

private theorem takes {w : G} {s : R} {i : C} (c : C) (h : S.group s i = w)
    (e : read S f s i = 2) : read S (turn f w c) s i = c := by
  unfold read at *
  simp [turn,h] at e ⊢
  rw [e,Equiv.swap_apply_right]

private theorem fixes {w : G} {s : R} (h : Uses S f w 2 s)
    (bad : Function.Injective (read S f s)) {c : C} (nc : c ≠ 2) :
    Good S (turn f w c) s := by
  obtain ⟨i,hi,ei⟩ := h
  obtain ⟨j,ej⟩ := Finite.surjective_of_injective bad c
  have ne : j ≠ i := by rintro rfl; exact nc (ej.symm.trans ei)
  have hj : S.group s j ≠ w := fun e => ne (S.distinct s (e.trans hi.symm))
  exact fun inj => ne (inj (((stays S f c hj).trans ej).trans (takes S f c hi ei).symm))

private theorem safe_option {w : G} {s : R} (h : Uses S f w 2 s) :
    Good S (turn f w 0) s ∨ Good S (turn f w 1) s := by
  obtain ⟨i,hi,ei⟩ := h
  by_cases bad : Function.Injective (read S (turn f w 0) s)
  · right
    have h0 := takes S f 0 hi ei
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective bad 1
    have ne : j ≠ i := by rintro rfl; rw [h0] at hj; contradiction
    have miss : S.group s j ≠ w := fun e => ne (S.distinct s (e.trans hi.symm))
    rw [stays S f 0 miss] at hj
    exact fun inj => ne (inj (((stays S f 1 miss).trans hj).trans (takes S f 1 hi ei).symm))
  exact .inl bad

/-- There is a choice protecting the old port in both its rows. -/
theorem safe_turn (cap : Limited S) {r : R} {w : G} (h : Uses S f w 2 r)
    (bad : Function.Injective (read S f r)) :
    ∃ c : C, c ≠ 2 ∧ ∀ s, Uses S f w 2 s → Good S (turn f w c) s := by
  by_cases more : ∃ s, s ≠ r ∧ Uses S f w 2 s
  · obtain ⟨s,ne,hs⟩ := more
    have pick : ∃ c : C, c ≠ 2 ∧ Good S (turn f w c) s := by
      rcases safe_option S f hs with ok|ok
      · exact ⟨0,by decide,ok⟩
      exact ⟨1,by decide,ok⟩
    obtain ⟨c,nc,ok⟩ := pick
    refine ⟨c,nc,?_⟩
    intro t ht
    rcases limited_uses S f cap w 2 hs h ht with e|rfl|rfl
    · contradiction
    · exact ok
    exact fixes S f h bad nc
  exact ⟨0,by decide,fun s hs => by
    have : s = r := by by_contra ne; exact more ⟨s,ne,hs⟩
    subst s
    exact fixes S f h bad (by decide)⟩

theorem new_defect {r : R} {w : G} {c : C} (h : Uses S f w 2 r)
    (others : ∀ s, s ≠ r → Good S f s)
    (safe : ∀ s, Uses S f w 2 s → Good S (turn f w c) s)
    {s : R} (bad : ¬ Good S (turn f w c) s) : Uses S f w c s := by
  have ne : s ≠ r := by rintro rfl; exact bad (safe _ h)
  by_contra miss
  apply bad
  have eq : read S (turn f w c) s = read S f s := by
    funext i
    by_cases hi : S.group s i = w
    · have nc : read S f s i ≠ c := fun e => miss ⟨i,hi,e⟩
      have nt : read S f s i ≠ 2 := fun e => bad (safe _ ⟨i,hi,e⟩)
      unfold read at *
      simp [turn,hi] at nc nt ⊢
      exact Equiv.swap_apply_of_ne_of_ne nc nt
    exact stays S f c hi
  unfold Good
  rw [eq]
  exact others s ne

/-- A safe turn creates at most two defects. In an obstruction at least one
of their outside pairs is connected using only good rows after the turn. -/
theorem reroute (cap : Limited S) {r : R} {w : G} (h : Uses S f w 2 r)
    (others : ∀ s, s ≠ r → Good S f s)
    (no : ¬ ∃ g, ∀ s, Good S g s)
    {c : C} (safe : ∀ s, Uses S f w 2 s → Good S (turn f w c) s) :
    ∃ s u v, s ≠ r ∧ Uses S f w c s ∧ u ≠ w ∧ v ≠ w ∧
      Demand S (turn f w c) s u v true ∧ Relation.ReflTransGen (Step S (turn f w c) 2) u v := by
  classical
  have get := @new_defect G R S f r w c h others safe
  have few : AtMostTwo fun s => ¬ Good S (turn f w c) s :=
    fun _ _ _ a b d => limited_uses S f cap w c (get a) (get b) (get d)
  have fail : ¬ ∃ x, ∀ s, Good S (flip (turn f w c) x) s :=
    fun ⟨_,ok⟩ => no ⟨_,ok⟩
  rw [repair_iff S _ few] at fail
  push Not at fail
  obtain ⟨s,u,v,e,p⟩ := fail
  have bad := neg_bad S _ e
  have use := get bad
  refine ⟨s,u,v,fun eq => bad (safe s (eq.symm ▸ h)),use,?_,?_,e,p⟩
  all_goals
    obtain ⟨l,hl,el⟩ := use
    have et : read S (turn f w c) s l = 2 := by
      unfold read at el ⊢
      simp [turn,hl] at el ⊢
      rw [el,Equiv.swap_apply_left]
    obtain ⟨i,j,k,_,rfl,rfl,hi,hj,_⟩ := e
    intro eq
    have e' := S.distinct s (eq.trans hl.symm)
    grind

/-- Use the full family of old component flips. The union graph retains
all old links as well as the links that the proposed turn would create. -/
theorem break_path (cap : Limited S) {r : R} {w : G} (h : Uses S f w 2 r)
    (others : ∀ s, s ≠ r → Good S f s)
    (safe : ∀ s, Uses S f w 2 s → Good S (move f w) s)
    (free : ∀ ⦃s u v⦄, Demand S (move f w) s u v true →
      ¬ Relation.ReflTransGen (fun i j => Step S f 2 i j ∨ Step S (move f w) 2 i j) u v) :
    ∃ x, (∀ s, s ≠ r → Good S (flip f x) s) ∧
      (∀ v, ¬ Step S (flip f x) (spin (x w) 1) w v) ∧
      ∀ s, Good S (flip (move f w) x) s := by
  have few : AtMostTwo fun s => ¬ Good S (move f w) s := by
    have get := @new_defect G R S f r w 0 h others safe
    exact fun _ _ _ a b d => limited_uses S f cap w 0 (get a) (get b) (get d)
  have sub {u v} (he : trial S f r w u v true) : demands S (move f w) u v true := by
    rcases he with ⟨s,ne,e⟩|e
    · exact (neg_bad S f e (others s ne)).elim
    exact e
  have thin : Thin (trial S f r w) := fun _ _ _ _ _ _ a b c =>
    few_defects S _ few (sub a) (sub b) (sub c)
  have bal : Balanced (trial S f r w) := by
    have rev := trial_rev S f r w
    rw [← signs_iff rev,two_repairs rev thin]
    intro u v neg joined
    obtain ⟨s,e⟩ := sub neg
    apply free e
    clear e neg
    induction joined with
    | refl => exact .refl
    | tail _ he ih =>
      apply ih.tail
      rcases he with ⟨s,_,a⟩|a
      · exact .inl ((positive_iff S f).mp ⟨s,a⟩)
      exact .inr ((positive_iff S _).mp a)
  obtain ⟨x,old,ok⟩ := (trial_iff S f r w).mp bal
  exact ⟨x,old,isolates S f w x ok,ok⟩

#print axioms flip_iff
#print axioms trial_iff
#print axioms isolates
#print axioms repair_iff
#print axioms safe_turn
#print axioms reroute
#print axioms break_path
end TripleKempe
