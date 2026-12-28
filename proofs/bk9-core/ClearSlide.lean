import VetoTurn

/-! Move a blank without creating a wall. -/
namespace Reopen.Door.Clear
open Finset Function Joint
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g h : State W} {q r : Q}
  {x y z : W} {s t : Slot} {a b i : C}

def Dry (B : Net W Q) (f : State W) := ∀ q, ¬Wall (view B f q)

structure Valid (B : Net W Q) (f : State W) : Prop where
  live : Live B f
  dry : Dry B f

noncomputable def put (g : State W) (x : W) (a : C) : State W :=
  fun v => if v = x then some a else g v

theorem putting (g : State W) (x : W) (a : C) : Change g (put g x a) x :=
  fun _ n => by simp [put,n]

@[simp] theorem placed (g : State W) (x : W) (a : C) : put g x a x = some a := by
  simp [put]

/-- On a blank too, there is at most one veto, including a wall veto. -/
theorem singleBan (S : Simple B) (l : Live B g) (q : Q) (x : W) :
    ∃ a, ∀ b, b ≠ a → Accept B g q x b := by
  by_cases hit : Meets B q x
  · obtain ⟨s,rfl⟩ := hit
    by_cases n : ∃ i a, Near B g q i a (B q s)
    · obtain ⟨i,a,m⟩ := n
      refine ⟨a,fun b ne h ch v => ⟨relax S l m.1 m.2.2 ch,fun w => ?_⟩⟩
      by_contra no
      obtain ⟨j,c,d,_,e⟩ := creates ch w no
      obtain ⟨u,p,r,t,_⟩ := overlap S q i j (B q s) (B q s)
      exact ne (Option.some.inj (v.symm.trans
        (e.trans ((d.2.2 u r t).symm.trans (m.2.2 u p t)))))
    obtain ⟨π,p⟩ := l q
    exact ⟨π s.1,fun b ne => Classical.byContradiction fun no =>
      ne (vetoPin S p no n).symm⟩
  exact ⟨0,fun b _ => away l hit b⟩

/-- Deleting an entry never creates a wall or invalidates a permutation. -/
theorem eraseLocal (ch : Change g h y) (blank : h y = none)
    (live : ∃ π, Legal (view B g q) π) (dry : ¬Wall (view B g q)) :
    (∃ π, Legal (view B h q) π) ∧ ¬Wall (view B h q) := by
  obtain ⟨π,p⟩ := live
  refine ⟨⟨π,p.1,fun t => ?_⟩,fun w => ?_⟩
  · change h _ ≠ _
    by_cases eq : B q t = y
    · simp [eq,blank]
    rw [ch _ eq]; exact p.2 t
  obtain ⟨_,_,_,_,e⟩ := creates ch w dry
  rw [blank] at e; contradiction

theorem eraseLegal (ch : Change g h y) (blank : h y = none)
    {π} (p : Legal (view B g q) π) : Legal (view B h q) π := by
  refine ⟨p.1,fun t => ?_⟩
  change h _ ≠ _
  by_cases eq : B q t = y
  · simp [eq,blank]
  rw [ch _ eq]; exact p.2 t

/-- Two ports each seeing only the same color can exchange colors. -/
theorem twinMoves (l : Live B g) (twin : Twin (view B g q) i) :
    Mobile (view B g q) i := by
  obtain ⟨j,c,ne,d,e⟩ := twin
  obtain ⟨π,p⟩ := l q
  refine ⟨π,π ∘ Equiv.swap i j,p,⟨p.1.comp (Equiv.swap i j).injective,?_⟩,
    by simp [p.1.eq_iff,Ne.symm ne]⟩
  rintro ⟨k,u⟩
  change view B g q (k,u) ≠ some (π (Equiv.swap i j k))
  by_cases eq : k = i
  · subst k; rw [Equiv.swap_apply_left,d,← e u]; exact p.2 (j,u)
  by_cases h : k = j
  · subst k; rw [Equiv.swap_apply_right,e,← d u]; exact p.2 (i,u)
  rw [Equiv.swap_apply_of_ne_of_ne eq h]
  exact p.2 (k,u)

theorem twinFree (S : Simple B) (l : Live B g) (twin : Twin (view B g q) t.1) :
    Free B g q (B q t) := by
  apply freeOfNoNear (fun _ => movable S (twinMoves l twin))
  intro i a n
  have m := touchPanel B q (t.1,!t.2) (pinPanel S (s := t) n.1)
  have d : B q (t.1,!t.2) ≠ B q t := (S q).ne (fun h => by
    have := congrArg Prod.snd h
    simp at this)
  obtain ⟨_,_,_,p,_⟩ := twin
  exact n.2.1 ((p t.2).trans ((p (!t.2)).symm.trans (n.2.2 _ m d)))

/-- At another clique, copying a mobile free entry into the blank
and erasing the entry cannot turn it into an obstructed blank.
Here f is the untouched board, and g agrees there off x. -/
theorem staysFree (S : Simple B) (G : Live B g) (dryG : ¬Wall (view B g q)) (blank : g x = none)
    (F : Live B f) (old : ∀ t, B q t ≠ x → g (B q t) = f (B q t))
    (move : Mobile (view B f q) s.1) (free : Free B f q (B q s))
    (val : g (B q s) = some a)
    (veto : Meets B q x → ¬Free B g q x) (allows : Accept B g q x a)
    (step : Change (put g x a) h (B q s)) (empty : h (B q s) = none) :
    Free B h q (B q s) := by
  have yx : B q s ≠ x := by rintro rfl; rw [blank] at val; contradiction
  have intact {π} (p : Legal (view B f q) π) : Legal (view B g q) π := by
    refine ⟨p.1,fun v => ?_⟩
    change g _ ≠ _
    by_cases e : B q v = x
    · simp [e,blank]
    rw [old v e]; exact p.2 v
  have mob : Mobile (view B g q) s.1 := by
    obtain ⟨π,ρ,p,o,d⟩ := move
    exact ⟨π,ρ,intact p,intact o,d⟩
  have keep {π} (p : Legal (view B g q) π) : Legal (view B h q) π := by
    apply eraseLegal step empty
    by_cases hit : Meets B q x
    · have veto := veto hit
      obtain ⟨t,rfl⟩ := hit
      have no : ¬∃ i b, Near B g q i b (B q t) := by
        rintro ⟨i,b,n⟩
        have si : s.1 ≠ i := by
          rintro rfl
          obtain ⟨_,_,p,o,d⟩ := mob
          exact d ((nearPin S n p).trans (nearPin S n o).symm)
        have eq := Option.some.inj (val.symm.trans (n.2.2 _ (touchPanel B q s si) yx))
        exact nearVeto S G n (eq ▸ allows)
      apply still S p (putting g (B q t) a)
      rw [placed]
      intro e
      obtain ⟨d,k⟩ := not_forall.mp (show ¬∀ c, Accept B g q (B q t) c from veto)
      have eq := vetoPin S p k no
      exact k (((Option.some.inj e).trans eq) ▸ allows)
    refine ⟨p.1,fun v => ?_⟩
    change put _ _ _ _ ≠ _
    rw [putting _ _ _ _ (fun e => hit ⟨v,e⟩)]
    exact p.2 v
  obtain ⟨π,ρ,p,o,d⟩ := mob
  have after : Mobile (view B h q) s.1 := ⟨_,_,keep p,keep o,d⟩
  apply freeOfNoNear (fun _ => movable S after)
  intro i b n
  have ready := allows _ (putting g x a) (placed ..)
  have dry : ¬Wall (view B (put g x a) q) := fun w => dryG (ready.2 w)
  have hx : h x = some a := (step _ (Ne.symm yx)).trans (placed ..)
  by_cases inside : x ∈ panel B q i
  · have eq := hx.symm.trans (n.2.2 _ inside (Ne.symm yx))
    apply dry
    refine wall_iff.mpr ⟨i,b,fun v m => ?_⟩
    by_cases e : v = B q s
    · subst v; rw [putting _ _ _ _ yx,val,eq]
    exact (step _ e).symm.trans (n.2.2 _ m e)
  obtain ⟨j,_,m⟩ := n
  -- The whole panel except the erased entry was already present.
  have before : Near B f q i b (B q s) := by
    refine ⟨j,?_,?_⟩
    · intro same
      apply dry
      refine wall_iff.mpr ⟨i,b,fun v mv => ?_⟩
      by_cases e : v = B q s
      · subst v; rw [putting _ _ _ _ yx,old s yx,same]
      exact (step _ e).symm.trans (m _ mv e)
    intro v mv e
    obtain ⟨u,rfl⟩ := incident mv
    have off : B q u ≠ x := fun h => inside (h ▸ mv)
    rw [← old u off,← putting g x a _ off,← step _ e]
    exact m _ mv e
  exact nearVeto S F before (free b)



structure Safe (B : Net W Q) (f g : State W) : Prop where
  live : Live B g
  keep : ∀ q, Wall (view B g q) → Wall (view B f q)

theorem Safe.trans (p : Safe B f g) (v : Safe B g h) : Safe B f h :=
  ⟨v.live,fun q w => p.keep q (v.keep q w)⟩

theorem Safe.valid (p : Safe B f g) (v : Valid B f) : Valid B g :=
  ⟨p.live,fun q w => v.dry q (p.keep q w)⟩

noncomputable def cut (f : State W) (x : W) : State W :=
  fun y => if y = x then none else f y

theorem cutting (f : State W) (x : W) : Change f (cut f x) x :=
  fun _ ne => by simp [cut,ne]

@[simp] theorem cutAt (f : State W) (x : W) : cut f x x = none := by simp [cut]

theorem safeCut (l : Live B f) (x : W) : Safe B f (cut f x) := by
  refine ⟨fun q => ?_,fun q w => ?_⟩
  · obtain ⟨π,p⟩ := l q
    exact ⟨π,eraseLegal (cutting f x) (cutAt ..) p⟩
  by_contra no
  exact (eraseLocal (cutting f x) (cutAt ..) (l q) no).2 w

theorem freeCut (nw : ¬Wall (view B f q)) (free : Free B f q x) :
    Free B (cut f x) q x := by
  intro d h e val
  have p := free d h (fun v ne => (e v ne).trans (cutting f x v ne)) val
  exact ⟨p.1,fun w => (nw (p.2 w)).elim⟩

/-- Slides exchange a blank with a colored row. During this search
we leave the equal monochromatic pairs at initial nonwalls untouched. -/
inductive Run (B : Net W Q) (f : State W) : ℕ → State W → W → Prop where
  | start (x : W) (b : Root B f x) : Run B f 0 (cut f x) x
  | step {n g x} (path : Run B f n g x) (h : State W) (y : W) (a : C)
      (good : Safe B g h) (copy : g y = some a) (edit : Change (put g x a) h y)
      (empty : h y = none)
      (q : Q) (veto : ¬Accept B g q x a)
      (openY : ∀ t, B q t = y → ¬Twin (view B f q) t.1) : Run B f (n+1) h y

variable {n : ℕ}

theorem Run.blank (p : Run B f n g x) : g x = none := by cases p <;> first | assumption | exact cutAt ..

theorem Run.safe (p : Run B f n g x) (F : Live B f) : Safe B f g := by
  induction p with
  | start => exact safeCut F _
  | step _ _ _ _ good _ _ _ _ _ _ ih => exact ih.trans good

theorem Run.untouched (p : Run B f n g x) (ne : y ≠ x)
    (early : ∀ k h, Run B f k h y → n ≤ k) : g y = f y := by
  induction p with
  | start => exact cutting _ _ _ ne
  | @step n g x path h z a _ _ edit _ _ _ _ ih =>
    have diff : y ≠ x := by
      rintro rfl
      have := early _ _ path
      omega
    rw [edit _ ne,putting _ _ _ _ diff]
    exact ih diff (fun k l u => Nat.le_of_succ_le (early k l u))

variable [Fintype Q]

structure Stuck (B : Net W Q) (f : State W) : Prop where
  simple : Simple B
  degree : ∀ x, deg B x ≤ 4
  good : Live B f
  blocked : ∀ ⦃n g x⦄, Run B f n g x → ∀ a, ¬Safe B g (put g x a)

theorem distinct (H : Stuck B f) (p : Run B f n g x) :
    deg B x = 4 ∧ (∀ q, Meets B q x → ¬Free B g q x) ∧
      ∀ q a, ¬Accept B g q x a → ∀ r, r ≠ q → Accept B g r x a := by
  have G := p.safe H.good
  let T := univ.filter fun q => Meets B q x
  choose b hb using fun q => singleBan H.simple G.live q x
  have mark (q a) (no : ¬Accept B g q x a) : q ∈ T ∧ b q = a :=
    ⟨mem_filter.mpr ⟨mem_univ _,Classical.byContradiction fun miss => no (away G.live miss a)⟩,
      Classical.byContradiction fun ne => no (hb q a (Ne.symm ne))⟩
  have req (a) : ∃ q, ¬Accept B g q x a := by
    by_contra! all
    have yes (q) := all q _ (putting g x a) (placed ..)
    exact H.blocked p a ⟨fun q => (yes q).1,fun q => (yes q).2⟩
  have cover : univ ⊆ T.image b := by
    intro a _
    obtain ⟨q,no⟩ := req a
    exact mem_image.mpr ⟨q,mark q a no⟩
  have size := card_le_card cover
  rw [card_univ,Fintype.card_fin] at size
  have le : #T ≤ 4 := H.degree x
  have inj : Set.InjOn b T := injOn_of_card_image_eq (le_antisymm card_image_le (le.trans size))
  refine ⟨le_antisymm le (size.trans card_image_le),?_,?_⟩
  · intro q hit free
    obtain ⟨r,no⟩ := req (b q)
    have eq : r = q := inj (mark r _ no).1
      (show q ∈ T from mem_filter.mpr ⟨mem_univ _,hit⟩) (mark r _ no).2
    exact no (eq.symm ▸ free (b q))
  intro q a no r ne
  by_contra o
  exact ne (inj (mark r _ o).1 (mark q _ no).1 ((mark r _ o).2.trans (mark q _ no).2.symm))

theorem Run.protect (H : Stuck B f) (p : Run B f n g x) :
    ∀ r t, ¬Wall (view B f r) → Twin (view B f r) t.1 → g (B r t) = f (B r t) := by
  induction p with
  | start x b =>
    intro r t nw d
    apply cutting
    intro eq
    subst x
    exact (distinct H (.start _ b)).2.1 r ⟨t,rfl⟩
      (freeCut nw (twinFree H.simple H.good d))
  | @step n g x path h y a good copy edit empty q veto ok ih =>
    intro r t nw d
    obtain ⟨j,b,ne,left,right⟩ := d
    have old : f (B r t) = some b := left t.2
    have same := ih r t nw ⟨j,b,ne,left,right⟩
    have off : B r t ≠ x := by
      intro e
      have v := same.trans old
      rw [e,path.blank] at v; contradiction
    have avoid : B r t ≠ y := by
      rintro rfl
      have rq : r ≠ q := by
        rintro rfl
        exact ok t rfl ⟨j,b,ne,left,right⟩
      have twin : Twin (view B g r) t.1 :=
        ⟨j,b,ne,fun e => (ih r (t.1,e) nw ⟨j,b,ne,left,right⟩).trans (left e),
          fun e => (ih r (j,e) nw ⟨_,b,Ne.symm ne,right,left⟩).trans (right e)⟩
      have G := path.safe H.good
      have pass := (distinct H path).2.2 q a veto r rq
      have free := staysFree H.simple G.live (fun w => nw (G.keep r w)) path.blank G.live (fun _ _ => rfl)
        (twinMoves G.live twin) (twinFree H.simple G.live twin) copy
        ((distinct H path).2.1 r) pass edit empty
      exact (distinct H (.step path h _ a good copy edit empty q veto ok)).2.1 r ⟨t,rfl⟩ free
    rw [edit _ avoid,putting _ _ _ _ off,same]

theorem Run.openAt (H : Stuck B f) (p : Run B f n g x) (m : B q t = x) (nw : ¬Wall (view B f q)) :
    ¬Twin (view B f q) t.1 := by
  intro d
  have u := p.protect H q t nw d
  obtain ⟨j,b,_,left,_⟩ := d
  have v : g (B q t) = some b := u.trans (left t.2)
  rw [m,p.blank] at v; contradiction

end Reopen.Door.Clear
