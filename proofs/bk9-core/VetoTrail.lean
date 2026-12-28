import VetoCount

/-! Follow successive objections as long as a later row does not
touch an earlier clique. -/
namespace Reopen.Door
open Finset Function Relation Joint
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g : State W} {q r : Q}
  {x y z : W} {n : ℕ} {D : Finset Q}

theorem patch (eq : view B f q = view B g q) (h : State W) (ch : Change g h y) :
    ∃ u, Change f u y ∧ u y = h y ∧ view B u q = view B h q := by
  let u := fun w => if w = y then h y else f w
  refine ⟨u,fun w ne => by simp [u,ne],by simp [u],funext fun s => ?_⟩
  by_cases e : B q s = y
  · simp [view,u,e]
  exact (ite_eq_right e).trans ((congrFun eq s).trans (ch _ e).symm)

theorem Free.keep (p : Free B f q x) (eq : view B f q = view B g q) : Free B g q x := by
  intro d h ch c
  obtain ⟨u,k,a,b⟩ := patch eq h ch
  have := p d u k (a.trans c)
  rwa [b,eq] at this

theorem Link.keep (e : Link B f q x y) (eq : view B f q = view B g q) :
    Link B g q x y := by
  obtain ⟨s,rfl⟩ := e.hit
  have c : f (B q s) = g (B q s) := congrFun eq s
  refine ⟨fun h => e.ban (h.keep eq.symm),by rw [← eq]; exact e.outside,
    by rw [← c]; exact e.colored,e.hit,e.free.keep eq,?_⟩
  intro h ch d
  obtain ⟨u,k,a,b⟩ := patch eq h ch
  exact (e.lift u k (by rw [a,c]; exact d)).keep b

inductive Trail (B : Net W Q) (f : State W) : ℕ → Finset Q → W → Prop where
  | start (x : W) (h : Root B f x) : Trail B f 0 ∅ x
  | step {n : ℕ} {D : Finset Q} {q : Q} {x y : W} (pre : Trail B f n D x)
      (e : Link B f q x y) (clean : ∀ r ∈ D, ¬Meets B r y) :
      Trail B f (n+1) (insert q D) y

theorem Trail.keep (t : Trail B f n D x) (roots : ∀ w, Root B f w → Root B g w)
    (eq : ∀ q ∈ D, view B f q = view B g q) : Trail B g n D x := by
  induction t with
  | start x h => exact .start x (roots x h)
  | @step n D q x y pre e clean ih =>
    exact .step (ih (fun r m => eq r (mem_insert_of_mem m)))
      (e.keep (eq q (mem_insert_self ..))) clean

variable [Fintype W] [Fintype Q]

theorem Link.notRoot (e : Link B f q x y) (H : Minimum B f) : ¬Root B f y := by
  rintro (b|⟨l,k,c,t,m⟩)
  · exact noBlankFree H b e.hit e.free
  have ne : q ≠ l := by rintro rfl; exact e.outside (wall_iff.mpr ⟨k,c,t⟩)
  exact outsideWall H t m ne e.hit e.free

theorem rootDemand (H : Minimum B f) (h : Root B f x) : 3 ≤ #(objections B f x) := by
  rcases h with b|⟨l,k,c,t,m⟩
  · have sub : univ.filter (fun r => Meets B r x) ⊆ objections B f x :=
      fun _ m => mem_filter.mpr ⟨mem_univ _,noBlankFree H b (mem_filter.mp m).2⟩
    exact le_trans (show 3 ≤ deg B x by rw [H.exactDeg]; decide) (card_le_card sub)
  exact panelDemand H t m

/-- If the last row could change, its change would leave the prefix
intact and give its predecessor a second free incidence. -/
theorem rigidTrail (H : Minimum B f) (t : Trail B f n D x) :
    3 ≤ #(objections B f x) ∧
    ∀ r, Meets B r x → Free B f r x → ¬Wall (view B f r) → r ∈ D := by
  induction n generalizing f D x with
  | zero =>
    cases t with
    | start x h =>
      refine ⟨rootDemand H h,?_⟩
      intro r hit free nw
      rcases h with b|⟨l,k,c,t,m⟩
      · exact (noBlankFree H b hit free).elim
      have ne : r ≠ l := by rintro rfl; exact nw (wall_iff.mpr ⟨k,c,t⟩)
      exact (outsideWall H t m ne hit free).elim
  | succ n ih =>
    cases t with
    | @step _ D q v _ pre e clean =>
      have no := e.notRoot H
      have many : 3 ≤ #(objections B f x) := by
        by_contra! few
        obtain ⟨_,a⟩ := e.colored
        obtain ⟨g,K,ch,diff,same⟩ := prepare H a (Nat.le_of_lt_succ few)
        have roots (w) (h : Root B f w) : Root B g w := by
          rcases h with b|⟨l,k,c,t,m⟩
          · exact .inl ((ch w (by rintro rfl; exact no (.inl b))).trans b)
          exact .inr ⟨l,k,c,fun v mv =>
            (ch v (fun h => no (.inr ⟨l,k,c,t,h ▸ mv⟩))).trans (t v mv),m⟩
        have eq (r) (m : r ∈ D) : view B f r = view B g r :=
          funext fun s => (ch _ (fun d => clean r m ⟨s,d⟩)).symm
        have nw : ¬Wall (view B g q) := by
          intro w
          have h : q ∈ walls B g := mem_filter.mpr ⟨mem_univ _,w⟩
          rw [same] at h
          exact e.outside (mem_filter.mp h).2
        have hit : Meets B q v := Classical.byContradiction fun h => e.ban (away H.live h)
        exact clean q ((ih K (pre.keep roots eq)).2 q hit (e.lift g ch diff) nw) e.hit
      refine ⟨many,fun r hit free _ => mem_insert.mpr (.inl ?_)⟩
      exact uniqueHelper H ⟨no,hit,free,many⟩ ⟨no,e.hit,e.free,many⟩

/-- A nonbacktracking walk r, x₀, q₁, x₁, ..., qₖ, xₖ in the incidence graph. -/
inductive Along (B : Net W Q) (r : Q) : ℕ → Q → W → Prop where
  | beginAt (x : W) (m : Meets B r x) : Along B r 0 r x
  | more {k : ℕ} {u q : Q} {x y : W} (p : Along B r k u x)
      (ne : u ≠ q) (d : x ≠ y) (mx : Meets B q x) (my : Meets B q y) :
      Along B r (k+1) q y

def ShortReturn (B : Net W Q) (L : ℕ) : Prop :=
  ∃ (r : Q) (k : ℕ) (q : Q) (y : W), 0 < k ∧ k ≤ L ∧ Along B r k q y ∧ Meets B r y

theorem Link.source (e : Link B f q x y) (H : Minimum B f) : Meets B q x :=
  Classical.byContradiction fun h => e.ban (away H.live h)

omit [Fintype W] [Fintype Q] in
theorem Link.diff (e : Link B f q x y) : x ≠ y := by rintro rfl; exact e.ban e.free

def Seen (B : Net W Q) (f : State W) (n : ℕ) (x : W) :=
  ∃ k ≤ n, ∃ D, Trail B f k D x

noncomputable def rows (B : Net W Q) (f : State W) (n : ℕ) :=
  univ.filter (Seen B f n)

theorem ancestor (H : Minimum B f) (t : Trail B f n D x) (m : r ∈ D) :
    ∃ j v k u, Seen B f j v ∧ Helper B f r v ∧ n = j + k ∧
      Along B r k u x ∧ Free B f u x := by
  induction t with
  | start => simp at m
  | @step n D q x y pre e clean ih =>
    rcases mem_insert.mp m with h|d
    · subst r
      exact ⟨n+1,y,0,q,⟨_,le_rfl,_,.step pre e clean⟩,
        ⟨e.notRoot H,e.hit,e.free,(rigidTrail H (.step pre e clean)).1⟩,rfl,.beginAt _ e.hit,e.free⟩
    obtain ⟨j,v,k,u,t,b,a,p,c⟩ := ih d
    have ne : u ≠ q := by rintro rfl; exact e.ban c
    exact ⟨j,v,k+1,q,t,b,by omega,.more p ne e.diff (e.source H) e.hit,e.free⟩

variable {L : ℕ}

noncomputable def sponsors (B : Net W Q) (f : State W) (n : ℕ) :=
  univ.filter fun q => ∃ y ∈ rows B f n, Helper B f q y

theorem sponsorBound (H : Minimum B f) (n : ℕ) : #(sponsors B f n) ≤ #(rows B f n) := by
  have : Nonempty W := by
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < #(holes f) by rw [H.one]; decide)
    exact ⟨x⟩
  choose! y m h using fun q (d : q ∈ sponsors B f n) => (mem_filter.mp d).2
  exact card_le_card_of_injOn y (fun q d => m q d) (fun q a r b e =>
    uniqueHelper H (h q a) (by rw [e]; exact h r b))

noncomputable def early (B : Net W Q) (f : State W) (L n : ℕ) :=
  if n < L then ∅ else (sponsors B f (n-L)).biUnion fun q =>
    univ.image (B q) \ rows B f (n-L)

theorem follow (H : Minimum B f) (tree : ¬ShortReturn B L)
    (m : y ∈ outputs B f (Seen B f n) q) :
    Meets B q y ∧ (y ∈ early B f L n ∨ (y ∈ rows B f (n+1) ∧ Helper B f q y)) := by
  obtain ⟨x,⟨k,kn,D,t⟩,e⟩ := (mem_filter.mp m).2
  refine ⟨e.hit,?_⟩
  by_cases clean : ∀ r ∈ D, ¬Meets B r y
  · have step := Trail.step t e clean
    exact .inr ⟨mem_filter.mpr ⟨mem_univ _,k+1,by omega,_,step⟩,
      e.notRoot H,e.hit,e.free,(rigidTrail H step).1⟩
  push Not at clean
  obtain ⟨r,mr,hit⟩ := clean
  obtain ⟨j,v,i,u,p,mv,len,a,c⟩ := ancestor H t mr
  have ne : u ≠ q := by rintro rfl; exact e.ban c
  have far : L < i+1 := lt_of_not_ge fun short =>
    tree ⟨r,i+1,q,y,by omega,short,.more a ne e.diff (e.source H) e.hit,hit⟩
  by_cases seen : y ∈ rows B f (n-L)
  · obtain ⟨j',le,D',p'⟩ := (mem_filter.mp seen).2
    exact .inr ⟨mem_filter.mpr ⟨mem_univ _,j',by omega,D',p'⟩,
      e.notRoot H,e.hit,e.free,(rigidTrail H p').1⟩
  left
  rw [early,ite_eq_right (by omega : ¬n < L)]
  obtain ⟨s,d⟩ := hit
  obtain ⟨k',kj,E,t'⟩ := p
  exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,v,mem_filter.mpr
    ⟨mem_univ _,k',by omega,E,t'⟩,mv⟩,mem_sdiff.mpr ⟨mem_image.mpr ⟨s,mem_univ _,d⟩,seen⟩⟩

theorem earlyBound (H : Minimum B f) (n L : ℕ) :
    #(early B f L n) ≤ 7 * #(rows B f (n-L)) := by
  unfold early
  split
  · simp
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _q ∈ sponsors B f (n-L), 7 := by
      apply sum_le_sum
      intro q m
      obtain ⟨v,mv,h⟩ := (mem_filter.mp m).2
      obtain ⟨s,d⟩ := h.2.1
      have sub : univ.image (B q) \ rows B f (n-L) ⊆ (univ.image (B q)).erase v := by
        intro w a
        exact mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp a).2 mv,(mem_sdiff.mp a).1⟩
      have le := card_le_card sub
      rw [card_erase_of_mem (mem_image.mpr ⟨s,mem_univ _,d⟩),
        card_image_of_injective _ (H.simple q)] at le
      simpa [Slot,C] using le
    _ = #(sponsors B f (n-L)) * 7 := by simp
    _ ≤ _ := by rw [Nat.mul_comm 7]; exact Nat.mul_le_mul_right _ (sponsorBound H _)

theorem outputBound (H : Minimum B f) (P T : W → Prop) (X : Finset W)
    (incl : ∀ y, Root B f y → T y)
    (cover : ∀ q y, y ∈ outputs B f P q → Meets B q y ∧ (y ∈ X ∨ (T y ∧ Helper B f q y))) :
    (∑ q, #(outputs B f P q)) + #(univ.filter (Root B f)) ≤
      #(univ.filter T) + 4 * #X := by
  let U := fun y => univ.filter fun q => y ∈ outputs B f P q
  have eq : (∑ q, #(outputs B f P q)) = ∑ y, #(U y) := by
    simp only [U,card_filter,outputs,mem_filter,mem_univ,true_and]
    rw [sum_comm]
  rw [eq]
  have one (y) : #(U y) + (if Root B f y then 1 else 0) ≤
      (if T y then 1 else 0) + (if y ∈ X then 4 else 0) := by
    have root (h : Root B f y) : T y := incl y h
    have get (q) (m : q ∈ U y) := cover q y (mem_filter.mp m).2
    by_cases bad : y ∈ X
    · have le : #(U y) ≤ deg B y := card_le_card fun q m =>
        mem_filter.mpr ⟨mem_univ _,(get q m).1⟩
      rw [H.exactDeg] at le
      by_cases h : Root B f y
      · simp [bad,h,root h,le]
      simp [bad,h]; omega
    have good (q) (m : q ∈ U y) := (get q m).2.resolve_left bad
    by_cases pos : (U y).Nonempty
    · obtain ⟨q,m⟩ := pos
      have le : #(U y) ≤ 1 := card_le_one.mpr fun u a v b =>
        uniqueHelper H (good u a).2 (good v b).2
      simpa [bad,(good q m).2.1,(good q m).1] using le
    rw [not_nonempty_iff_eq_empty.mp pos,card_empty]
    by_cases h : Root B f y
    · simp [h,root h]
    simp [h]
  have b := sum_le_sum (s := univ) (fun y _ => one y)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at b
  simpa [Nat.mul_comm] using b

theorem tally (H : Minimum B f) (P T : W → Prop) (X : Finset W)
    (rigid : ∀ x, P x → 3 ≤ #(objections B f x))
    (incl : ∀ y, Root B f y → T y)
    (cover : ∀ q y, y ∈ outputs B f P q → Meets B q y ∧ (y ∈ X ∨ (T y ∧ Helper B f q y))) :
    3 * #(univ.filter P) + 2 + 10 * #(walls B f) ≤ 2 * #(univ.filter T) + 8 * #X := by
  have u := sum_le_sum (s := univ) (fun q _ => (expansion H P q).2)
  rw [sum_add_distrib,← mul_sum,← sum_filter] at u
  have l : 3 * #(univ.filter P) ≤ ∑ q, #((tax B f q).filter P) := by
    have term (q) : (tax B f q).filter P =
        (univ.filter P).filter (fun x => ¬Free B f q x) := by
      unfold tax
      rw [filter_filter,filter_filter]; simp_rw [and_comm]
    simp_rw [term]
    calc
      _ = ∑ _x ∈ univ.filter P, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ univ.filter P, #(objections B f x) := by
        apply sum_le_sum
        intro x m
        exact rigid x (mem_filter.mp m).2
      _ = _ := by simp only [objections,card_filter]; rw [sum_comm]
  have out := outputBound H P T X incl cover
  have r := (rootBounds H).1
  unfold walls at r ⊢
  simp at u
  omega

theorem growth (H : Minimum B f) (tree : ¬ShortReturn B L) (n : ℕ) :
    3 * #(rows B f n) + 2 ≤ 2 * #(rows B f (n+1)) + 8 * #(early B f L n) := by
  have b := tally H (Seen B f n) (Seen B f (n+1)) (early B f L n)
    (by rintro x ⟨_,_,_,t⟩; exact (rigidTrail H t).1)
    (fun y h => ⟨0,Nat.zero_le _,_,.start y h⟩) (by
      intro q y m
      obtain ⟨h,d|⟨u,v⟩⟩ := follow H tree m
      · exact ⟨h,.inl d⟩
      exact ⟨h,.inr ⟨(mem_filter.mp u).2,v⟩⟩)
  unfold rows
  omega

private theorem jump (s : ℕ → ℕ) (a d : ℕ)
    (h : ∀ i < a+d, 7 * s i ≤ 5 * s (i+1)) :
    7^d * s a ≤ 5^d * s (a+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ,Nat.mul_right_comm _ 7, Nat.mul_assoc _ 5,
      Nat.mul_comm _ 7]
    have l := Nat.mul_le_mul_left 7 (ih (fun i m => h i (by omega)))
    have r := Nat.mul_le_mul_left (5^d) (h (a+d) (by omega))
    rw [← Nat.mul_assoc 7 (5^d), Nat.mul_comm 7 (5^d), Nat.mul_assoc (5^d)] at l
    exact l.trans r

/-- A trapped minimum forces a short return in the incidence graph.
The 17 is chosen so that (7/5)^17 ≥ 280. -/
theorem shortReturn (H : Minimum B f) : ShortReturn B 17 := by
  by_contra tree
  let s := fun n => #(rows B f n)
  have step (n) : 7 * s n + 1 ≤ 5 * s (n+1) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have g : 3 * s n + 2 ≤ 2 * s (n+1) + 8 * #(early B f 17 n) := growth H tree n
      by_cases small : n < 17
      · rw [early,ite_eq_left small,card_empty] at g
        omega
      have far := jump s (n-17) 17 (fun i m => by
        have := ih i (by omega)
        omega)
      rw [Nat.sub_add_cancel (by omega : 17 ≤ n)] at far
      have b : #(early B f 17 n) ≤ 7 * s (n-17) := earlyBound H n 17
      have coef : (5:ℕ)^17 * 280 ≤ 7^17 := by decide
      have lag : 280 * s (n-17) ≤ s n := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < (5:ℕ)^17 by decide)
        rw [← Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ coef).trans far
      omega
  have inc (n) : n ≤ s n := by
    induction n with
    | zero => omega
    | succ n ih => have := step n; omega
  exact Nat.not_succ_le_self _ ((inc (Fintype.card W + 1)).trans (card_le_univ _))

theorem repairOrReturn (simpB : Simple B) (degree : ∀ x, deg B x = 4)
    {p : Witness Q} (inj : ∀ q, Injective (p q)) (one : #(bad B p p) = 1) :
    (∃ r, ReflTransGen (High B 1) p r ∧ bad B r r = ∅) ∨
      (29 ≤ Fintype.card Q ∧ ShortReturn B 17) := by
  by_cases few : Fintype.card Q ≤ 28
  · exact .inl (through28 simpB degree inj one few)
  obtain ⟨r,path,done|⟨_,_,_,H,_⟩⟩ := splitRainbow simpB degree inj one
  · exact .inl ⟨r,path,done⟩
  exact .inr ⟨by omega,shortReturn H⟩

end Reopen.Door
