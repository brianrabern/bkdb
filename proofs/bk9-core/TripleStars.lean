import TripleFive

/-! A star on the only full label cannot obstruct replay.
See docs/TRIANGLE_STARS.md for the graph reductions. -/
namespace TripleStars
open TripleGrowth TripleReplay Finset
open scoped Classical
variable {V L : Type} [Fintype L] {B : Board V L} {X d l : L}
  {K : Finset L} {S : Finset V}

/-- A port missing S meets three distinct trial middles. If two
miss the same coordinate, take that pair. Otherwise take all three. -/
theorem combine (q : C → V) (inj : Function.Injective q) (p : C)
    (miss : (∑ v ∈ S, B.wt l p v) = 0)
    (pos : ∀ i, 1 ≤ B.wt l p (q i)) :
    (∃ i j, i ≠ j ∧ B.Clear l (insert (q i) (insert (q j) S))) ∨
    (B.Clear l (insert (q 0) (insert (q 1) (insert (q 2) S))) ∧
      4 ≤ B.useAt l (q 0) + B.useAt l (q 1) + B.useAt l (q 2)) := by
  have old (v) (hv : v ∈ S) (c : Bool) : B.mark l p v c = 0 := by
    have h := single_le_sum (f := B.wt l p) (fun _ _ => Nat.zero_le _) hv
    rw [miss] at h
    unfold Board.wt at h
    cases c <;> omega
  by_cases pair : ∃ i j, i ≠ j ∧ ∃ c, B.mark l p (q i) c = 0 ∧ B.mark l p (q j) c = 0
  · obtain ⟨i,j,ne,c,a,b⟩ := pair
    have u := pos i
    have v := pos j
    unfold Board.wt at u v
    refine .inl ⟨i,j,ne,p,?_⟩
    intro k w hw h
    simp only [mem_insert] at hw
    rcases hw with rfl|rfl|m
    · exact ⟨q j,by simp,(inj.ne ne).symm,by cases c <;> cases k <;> omega⟩
    · exact ⟨q i,by simp,inj.ne ne,by cases c <;> cases k <;> omega⟩
    rw [old w m] at h
    omega
  have one (i j : C) (ne : i ≠ j) (c : Bool) :
      0 < B.mark l p (q i) c ∨ 0 < B.mark l p (q j) c := by
    by_contra! h
    exact pair ⟨i,j,ne,c,by omega,by omega⟩
  have two (c : Bool) :
      2 ≤ B.mark l p (q 0) c + B.mark l p (q 1) c + B.mark l p (q 2) c := by
    have := one 0 1 (by decide) c
    have := one 1 2 (by decide) c
    have := one 0 2 (by decide) c
    omega
  refine .inr ⟨⟨p,?_⟩,?_⟩
  · intro c v hv h
    simp only [mem_insert] at hv
    rcases hv with rfl|rfl|rfl|m
    · rcases one 1 2 (by decide) c with a|a
      · exact ⟨_,by simp,inj.ne (by decide),a⟩
      · exact ⟨_,by simp,inj.ne (by decide),a⟩
    · rcases one 0 2 (by decide) c with a|a
      · exact ⟨_,by simp,inj.ne (by decide),a⟩
      · exact ⟨_,by simp,inj.ne (by decide),a⟩
    · rcases one 0 1 (by decide) c with a|a
      · exact ⟨_,by simp,inj.ne (by decide),a⟩
      · exact ⟨_,by simp,inj.ne (by decide),a⟩
    rw [old v m] at h
    omega
  · have a := B.port_le l p (q 0)
    have b := B.port_le l p (q 1)
    have c := B.port_le l p (q 2)
    unfold Board.wt at a b c
    have := two true
    have := two false
    omega


/-- If one trial has only one spare contact live, its blocker takes
both old contacts. It must then block all three trials by itself. -/
theorem full (trap : B.Trapped) (a : Ready B K S) (cap : B.room K S ≤ 5)
    (k : d ∈ K) (hd : d ∈ B.demands) (block : ¬ B.Clear d S)
    (A : Trials B d S ∅) (i : C) (hi : i ∈ A.safe) :
    2 ≤ ∑ j ∈ K.erase d, B.useAt j (A.q i) := by
  have far : (K.erase d ∩ B.demands).Nonempty := by
    obtain ⟨y,hy,ne⟩ := exists_mem_ne (a := d) a.2.2
    exact ⟨y,mem_inter.mpr ⟨mem_erase.mpr ⟨ne,(mem_inter.mp hy).1⟩,(mem_inter.mp hy).2⟩⟩
  have fixed (j : C) (hj : j ∈ A.safe) {T : Finset V} (st : S ⊆ T) (u : A.q j ∈ T) :
      B.Fixed (K.erase d) T :=
    B.retire a.1 st ((A.path j).inside u (st (A.free j hj).2.2))
  have near : ∃ y ∈ B.demands, y ∉ K.erase d := ⟨d,hd,notMem_erase _ _⟩
  by_contra! weak
  obtain ⟨l,hl,c⟩ := B.block trap (fixed i hi (subset_insert _ _) (mem_insert_self _ _)) near far
  have h := B.three block
  have e := B.erase_room k S
  have g := B.three c
  rw [show B.used l (insert (A.q i) S) = B.useAt l (A.q i) + B.used l S from
    sum_insert (A.free i hi).1] at g
  have := B.erase_at hl (A.q i)
  have z := B.erase_room hl S
  have zero : B.room ((K.erase d).erase l) S = 0 := by omega
  have all : A.safe = univ := by
    apply eq_univ_of_card
    change A.safe.card = 3
    have : A.safe.card ≤ 3 := card_le_univ _
    have n := A.spend
    simp only [Board.used,sum_empty] at n
    have := A.count
    omega
  have mem (j) : j ∈ A.safe := all ▸ mem_univ _
  have out (j) := (A.free j (mem j)).1
  have two (j) : B.useAt l (A.q j) +
      (∑ r ∈ (K.erase d).erase l, B.useAt r (A.q j)) ≤ 2 := by
    have := B.degree_le K (A.q j)
    have := (A.path j).mid
    have := B.erase_at k (A.q j)
    have := B.erase_at hl (A.q j)
    omega
  have test {T : Finset V} (st : S ⊆ T) (j) (m : A.q j ∈ T)
      (small : B.room ((K.erase d).erase l) T ≤ 2) : ¬ B.Clear l T := by
    intro clear
    obtain ⟨r,hr,b⟩ := B.block trap (fixed j (mem j) st m) near far
    have rn : r ≠ l := by rintro rfl; contradiction
    have := B.erase_room (mem_erase.mpr ⟨rn,hr⟩) T
    have := B.three b
    omega
  obtain ⟨p,m⟩ := B.low_port (n := 1) (l := l) (S := S) (by omega)
  have pos (j) : 1 ≤ B.wt l p (A.q j) := by
    have b := test (subset_insert _ _) j (mem_insert_self _ _)
      (by rw [B.insert_room _ (out j)]; have := two j; omega)
    obtain ⟨w,hw,u⟩ := B.touch b p
    rcases mem_insert.mp hw with rfl|o
    · exact u
    have := single_le_sum (f := B.wt l p) (fun _ _ => Nat.zero_le _) o
    omega
  have use (j) := (pos j).trans (B.port_le _ _ _)
  have inj : Function.Injective A.q := by
    intro r s eq
    by_contra ne
    have b := addTwo (B := B) ne d (A.q r)
    rw [(A.path r).wt,(A.path s).wt,ite_eq_left rfl,ite_eq_left eq] at b
    have := B.degree_le K (A.q r)
    have := B.erase_at k (A.q r)
    have := B.erase_at hl (A.q r)
    have := use r
    omega
  rcases combine A.q inj p (by omega : (∑ v ∈ S, B.wt l p v) = 0) pos with
    ⟨r,s,ne,clear⟩|⟨clear,cost⟩
  · refine test ((subset_insert _ _).trans (subset_insert _ _)) r (mem_insert_self _ _) ?_ clear
    rw [B.insert_room _ (by simp [inj.ne ne,out r]),B.insert_room _ (out s)]
    have := two r
    have := two s
    have := use r
    have := use s
    omega
  · refine test (((subset_insert _ _).trans (subset_insert _ _)).trans (subset_insert _ _))
      0 (mem_insert_self _ _) ?_ clear
    rw [B.insert_room _ (by simp [inj.ne (by decide : (0 : C) ≠ 1),
      inj.ne (by decide : (0 : C) ≠ 2),out]),B.insert_room _
      (by simp [inj.ne (by decide : (1 : C) ≠ 2),out]),B.insert_room _ (out 2)]
    have := two 0
    have := two 1
    have := two 2
    omega


/-- The old five-contact input is needed only after retiring X. -/
def After (B : Board V L) (X : L) : Prop :=
  ∀ K S, Ready B K S → B.room K S ≤ 5 → X ∉ K →
    ∀ d ∈ K, d ∈ B.demands → B.Clear d S

theorem staged (trap : B.Trapped) (many : 4 ≤ B.demands.card)
    (bg : X ∉ B.demands) (free : ShortFree B X) (after : After B X) : Staged B X := by
  intro K S a cap phase d k hd
  by_cases x : X ∈ K
  · have ex := phase.resolve_left (not_not.mpr x)
    by_contra c
    have cost := B.three c
    have e := B.erase_room k S
    have u := B.erase_room (mem_erase.mpr ⟨show X ≠ d by rintro rfl; contradiction,x⟩) S
    have cov : Covered B X K S := by
      intro v hv
      have z := single_le_sum (f := B.useAt X) (fun _ _ => Nat.zero_le _) hv
      change B.useAt X v ≤ B.used X S at z
      exact .inl (by omega)
    obtain ⟨A⟩ := trialsAt (D := ∅) (by simp) (by simp) hd c
    have n := A.count
    have m := A.spend
    simp only [Board.used,sum_empty] at m
    have := A.charge trap many free ex hd k cov (full trap a cap k hd c A)
    omega
  exact after K S a cap x d k hd

/-- A single surviving full background label may have arbitrary stars. -/
theorem separate (many : 4 ≤ B.demands.card) (bg : X ∉ B.demands)
    (free : ShortFree B X) (paired : Paired B) (dbl : Double B X)
    (light : ∀ l, l ∉ B.demands → l ≠ X → B.Light l)
    (after : B.Trapped → After B X) : ∃ K S, B.Separates K S := by
  by_contra! trap
  apply impossible (X := X) _ many free dbl
  exact ⟨trap,staged trap many bg free (after trap),bg,
    fun l n e _ => shortStep paired n (light l n e)⟩

#print axioms combine
#print axioms full
#print axioms staged
#print axioms separate


/-- When a split points at the full star, deleting its demand
leaves at least three demands, and no full background label. -/
theorem three (many : 3 ≤ B.demands.card) (light : B.LightBackground)
    (five : B.Trapped → Five B) : ∃ K S, B.Separates K S := by
  by_contra! trap
  have step (K : Finset L) (S : Finset V) (a : Ready B K S) (cap : B.room K S ≤ 5) :
      False := by
    induction K using Finset.strongInductionOn generalizing S with
    | _ K ih =>
      obtain ⟨l,hl,b⟩ := B.block trap a.1 a.2.1 (card_pos.mp (by have := a.2.2; omega))
      have nd : l ∉ B.demands := fun hd => b (five trap _ _ a cap l hl hd)
      obtain ⟨T,f,h⟩ := B.background light hl nd a.1 b
      apply ih _ (erase_ssubset hl) T _ (h.trans cap)
      obtain ⟨_,⟨d,hd,out⟩,far⟩ := a
      refine ⟨f,⟨d,hd,fun m => out (mem_of_mem_erase m)⟩,?_⟩
      rwa [show K.erase l ∩ B.demands = K ∩ B.demands by
        ext i; by_cases e : i = l <;> simp [e,nd]]
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < B.demands.card by omega)
  obtain ⟨m,t,P⟩ := path hd 0
  obtain ⟨a,_,h,_⟩ := startAt (n := 2) le_rfl many hd P
  exact step _ _ a h

/-- Identify a short star along its singleton edge. -/
theorem contract (left right : ℕ) (star : left + 3 ≤ 4) (edge : right + 1 ≤ 4) :
    left + right ≤ 4 := by omega

/-- Restore the star center first and its demand second. The chosen
first edge at the demand may end at the center. -/
theorem restore {w u d v : V} (ne : w ≠ d) (off : u ≠ d) (c : V → Bool)
    (E : List (V × V)) (hw : ∀ e ∈ E, e.1 ≠ w ∧ e.2 ≠ w)
    (hd : ∀ e ∈ E, e.1 ≠ d ∧ e.2 ≠ d) (h : TripleFive.Quiet c E) :
    ∃ b : V → Bool, (∀ t, t ≠ d → t ≠ w → b t = c t) ∧
      TripleFive.Quiet b ((d,v) :: (w,u) :: E) := by
  obtain ⟨a,f,g⟩ := TripleFive.restore c E hw h
  have m : ∀ e ∈ (w,u) :: E, e.1 ≠ d ∧ e.2 ≠ d := by
    intro e he
    rcases List.mem_cons.mp he with rfl|mem
    · exact ⟨ne,off⟩
    exact hd e mem
  obtain ⟨b,k,z⟩ := TripleFive.restore (u := v) a _ m g
  exact ⟨b,fun t x y => (k t x).trans (f t y),z⟩

#print axioms three
#print axioms contract
#print axioms restore

/-- What the graph reduction must supply when a target has just one
candidate. A full port supported on only two vertices is light too,
so Double is requested only for a non-light label. -/
structure Prepared (B : Board V L) (X : L) : Prop where
  free : ShortFree B X
  paired : Paired B
  dbl : Double B X
  after : B.Trapped → After B X

variable (P : L → C → Prop) (F : Finset L)

/-- Only a target with at most one candidate needs a path board.
Its non-light backgrounds must be among those candidates.
The split case can instead give an immediate contradiction. -/
def Reduced (V : Type) : Prop :=
  ∀ z : C, (∀ x ∈ F, ∀ y ∈ F, ¬ P x z → ¬ P y z → x = y) →
    ∃ B : Board V L, B.Trapped ∧ 4 ≤ B.demands.card ∧
      ∀ l, l ∉ B.demands → ¬ B.Light l → l ∈ F ∧ ¬ P l z ∧ Prepared B l

/-- For a scene, the palette condition follows from the projected
edge counts. The original palette is kept through contractions. -/
theorem candidate (D : Scene V L) (cover : ∀ l, D.Extra l → l ∈ F)
    (z : C) (l : L) (nd : l ∉ (D.board z).demands) (hard : ¬ (D.board z).Light l) :
    l ∈ F ∧ ¬ D.palette l z := by
  obtain ⟨six,m⟩ := D.heavy z l nd hard
  refine ⟨cover _ ⟨six,?_,⟨z,m⟩⟩,m⟩
  intro w hw
  exact nd (((D.guard w l hw).2 z).mp m ▸ hw)

theorem reserve (red : Reduced P F V) (z : C) :
    ∃ x y, x ≠ y ∧ x ∈ F ∧ y ∈ F ∧ ¬ P x z ∧ ¬ P y z := by
  by_contra! bad
  have unique (x) (hx : x ∈ F) (y) (hy : y ∈ F) (a : ¬ P x z) (b : ¬ P y z) :
      x = y := by
    by_contra ne
    exact b (bad x y ne hx hy a)
  obtain ⟨B,trap,many,cand⟩ := red z unique
  by_cases all : B.LightBackground
  · obtain ⟨K,S,h⟩ := B.separate all many
    exact trap K S h
  unfold Board.LightBackground at all
  push Not at all
  obtain ⟨x,n,h⟩ := all
  obtain ⟨hx,m,b⟩ := cand x n h
  have light (l) (nd : l ∉ B.demands) (ne : l ≠ x) : B.Light l := by
    by_contra hard
    obtain ⟨hl,a,_⟩ := cand l nd hard
    exact ne (unique l hl x hx a m)
  obtain ⟨K,S,cut⟩ := separate many n b.free b.paired b.dbl light b.after
  exact trap K S cut

/-- Include even the selectors using all three colors in F. -/
noncomputable def colors (l : L) : Finset C := univ.filter (P l)

theorem omissions (red : Reduced P F V) :
    6 + (∑ l ∈ F, (colors P l).card) ≤ 3 * F.card := by
  have quota (z : C) (_ : z ∈ univ) :
      2 + (F.filter fun l => P l z).card ≤ F.card := by
    obtain ⟨x,y,ne,hx,hy,a,b⟩ := reserve P F red z
    have sub : ({x,y} : Finset L) ⊆ F.filter fun l => ¬ P l z := by
      intro l m
      rcases mem_insert.mp m with rfl | m
      · exact mem_filter.mpr ⟨hx,a⟩
      rw [mem_singleton.mp m]
      exact mem_filter.mpr ⟨hy,b⟩
    have h := card_le_card sub
    rw [card_pair ne] at h
    have := card_filter_add_card_filter_not (s := F) (fun l => P l z)
    omega
  have z := sum_le_sum quota
  have cardP {α : Type} (F : Finset α) (P : α → Prop) [DecidablePred P] :
      (F.filter P).card = ∑ l ∈ F, if P l then 1 else 0 := by
    rw [← sum_filter]
    simp
  simp only [cardP,sum_add_distrib,sum_const,card_univ,
    show Fintype.card C = 3 from rfl] at z
  unfold colors
  simp only [cardP]
  rw [sum_comm] at z
  simpa using z

/-- At most three available selectors force all three to be monochromatic. -/
theorem rigid (red : Reduced P F V)
    (present : ∀ l ∈ F, ∃ z, P l z) :
    3 ≤ F.card ∧ (F.card ≤ 3 → ∀ l ∈ F, (colors P l).card = 1) := by
  have count := omissions P F red
  have each (l) (m : l ∈ F) : 1 ≤ (colors P l).card := by
    obtain ⟨z,h⟩ := present l m
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have pos := sum_le_sum each
  simp at pos
  refine ⟨by omega,?_⟩
  intro small l m
  have e := add_sum_erase F (fun j => (colors P j).card) m
  have r := sum_le_sum (s := F.erase l) (fun j hj => each j (mem_of_mem_erase hj))
  simp at r
  have := card_erase_add_one m
  have := each l m
  omega

/-- At 55 triangles, 37 stationary triangles leave just 18
selectors. One mixed palette already uses too much of the reserve. -/
theorem mixed (red : Reduced P F V)
    (present : ∀ l ∈ F, ∃ z, P l z)
    (l : L) (m : l ∈ F) {x y : C} (ne : x ≠ y)
    (a : P l x) (b : P l y) : 4 ≤ F.card := by
  by_contra! small
  have e := (rigid P F red present).2 (by omega) l m
  have sub : ({x,y} : Finset C) ⊆ colors P l := by
    intro z h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,a⟩
    · exact mem_filter.mpr ⟨mem_univ _,b⟩
  have := card_le_card sub
  rw [card_pair ne,e] at this
  omega

/-- The monochromatic client bound is a separate input, needed only
when at most two rows remain after accounting for the full selectors. -/
theorem rows (red : Reduced P F V)
    (present : ∀ l ∈ F, ∃ z, P l z)
    (r terminals guards spare : ℕ)
    (account : terminals + 6 * (guards + F.card) + spare = r)
    (t : 15 ≤ terminals) (g : 12 ≤ guards)
    (more : terminals < 18 → 14 ≤ guards)
    (mono : terminals = 18 → guards = 12 → spare ≤ 2 →
      (∀ l ∈ F, (colors P l).card = 1) → guards ≤ 3 * F.card)
    (top : terminals ≤ 18) : 111 ≤ r := by
  obtain ⟨lower,eq⟩ := rigid P F red present
  by_contra! small
  have := mono (by omega) (by omega) (by omega) (eq (by omega))
  omega

theorem order (r stationary selectors : ℕ) (h : 111 ≤ r)
    (pairs : r ≤ 3 * stationary - 3) (slots : r ≤ 6 * selectors) :
    38 ≤ stationary ∧ 19 ≤ selectors ∧ 57 ≤ stationary + selectors := by omega

/-- The next possible equality has just three spare rows. -/
theorem boundary (red : Reduced P F V) (present : ∀ l ∈ F, ∃ z, P l z)
    (r stationary selectors terminals guards spare : ℕ) (low : 111 ≤ r)
    (pairs : r ≤ 3 * stationary - 3) (slots : r ≤ 6 * selectors)
    (size : stationary + selectors ≤ 57)
    (account : terminals + 6 * (guards + F.card) + spare = r)
    (t : 15 ≤ terminals) (top : terminals ≤ 18) (g : 12 ≤ guards)
    (more : terminals < 18 → 14 ≤ guards) :
    r = 111 ∧ stationary = 38 ∧ selectors = 19 ∧ terminals = 18 ∧
    guards = 12 ∧ F.card = 3 ∧ spare = 3 ∧ ∀ l ∈ F, (colors P l).card = 1 := by
  obtain ⟨lower,eq⟩ := rigid P F red present
  obtain ⟨_,_,_⟩ := order r stationary selectors low pairs slots
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,eq (by omega)⟩

#print axioms candidate
#print axioms reserve
#print axioms omissions
#print axioms rigid
#print axioms mixed
#print axioms rows
#print axioms order
#print axioms boundary
end TripleStars
