import ClearSlide

/-! Two kinds of exit on the first visit to a clique. -/
namespace Reopen.Door.Clear
open Finset Function Joint
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g h : State W} {q r : Q}
  {x y : W} {s t : Slot} {a b i : C} {n : ℕ}

structure First (B : Net W Q) (f : State W) (q : Q) where
  age : ℕ
  g : State W
  s : Slot
  run : Run B f age g (B q s)
  least : ∀ k h t, Run B f k h (B q t) → age ≤ k

theorem First.old (A : First B f q) (p : Run B f n g x) (le : n ≤ A.age)
    (t) (ne : B q t ≠ x) : g (B q t) = f (B q t) :=
  p.untouched ne (fun k h w => le.trans (A.least k h t w))

-- The two local moves use only the board at arrival.
structure Visit (B : Net W Q) (f : State W) (q : Q) where
  g : State W
  s : Slot
  blank : g (B q s) = none
  old : ∀ t, B q t ≠ B q s → g (B q t) = f (B q t)

def First.visit (A : First B f q) : Visit B f q :=
  ⟨A.g,A.s,A.run.blank,A.old A.run le_rfl⟩

theorem Visit.intact (A : Visit B f q) {π} (p : Legal (view B f q) π) :
    Legal (view B A.g q) π := by
  refine ⟨p.1,fun v => ?_⟩
  change A.g _ ≠ _
  by_cases e : B q v = B q A.s
  · rw [e,A.blank]; simp
  rw [A.old v e]
  exact p.2 v

/-- An exit has a local certificate at the issuing clique, and
was originally mobile and free there. -/
structure Exit (A : Visit B f q) (t : Slot) : Prop where
  mobile : Mobile (view B f q) t.1
  free : Free B f q (B q t)
  untied : ¬Twin (view B f q) t.1
  slide : ∃ a, f (B q t) = some a ∧ A.g (B q t) = some a ∧
    ¬Accept B A.g q (B q A.s) a ∧
    ∀ h, Change (put A.g (B q A.s) a) h (B q t) → h (B q t) = none →
      (∃ π, Legal (view B h q) π) ∧ ¬Wall (view B h q)

theorem hardExit (S : Simple B) (F : Live B f) (A : Visit B f q)
    {π} (ok : Legal (view B f q) π)
    (ban : ¬Accept B A.g q (B q A.s) (π A.s.1)) (pin : ¬Mobile (view B f q) A.s.1)
    (m : t ∈ pay (view B f q) (π A.s.1)) : Exit A t := by
  obtain ⟨mov,val,single⟩ := (mem_filter.mp m).2
  have ne : t.1 ≠ A.s.1 := by rintro e; exact pin (e ▸ mov)
  have diff : B q t ≠ B q A.s := (S q).ne (fun e => ne (congrArg Prod.fst e))
  have orig := (A.old t diff).trans val
  refine ⟨mov,supportFree S F ok pin mov val,?_,π A.s.1,val,orig,ban,?_⟩
  · rintro ⟨_,c,_,d,_⟩
    have eq := Option.some.inj ((d t.2).symm.trans val)
    have := single (!t.2) ((d _).trans (congrArg some eq))
    simp at this
  intro h step blank
  have same (v) (u : B q v ≠ B q t) (w : B q v ≠ B q A.s) :
      h (B q v) = f (B q v) := by
    rw [step _ u,putting _ _ _ _ w,A.old _ w]
  have hx : h (B q A.s) = some (π A.s.1) := (step _ (Ne.symm diff)).trans (placed ..)
  obtain ⟨ρ,inj,atT,fit⟩ := transfer ok pin mov
  refine ⟨⟨ρ,inj,fun v => ?_⟩,?_⟩
  · change h _ ≠ _
    by_cases u : B q v = B q t
    · simp [u,blank]
    by_cases w : B q v = B q A.s
    · rw [S q w,hx]; exact fun e => ne (inj (atT.trans (Option.some.inj e)))
    rw [same v u w]
    by_cases d : v.1 = t.1
    · rw [d,atT]
      intro e
      exact u (congrArg (B q) (Prod.ext d (single v.2 (by rw [← d]; exact e))))
    exact fit v d
  intro wall
  obtain ⟨i,c,solid⟩ := wall_iff.mp wall
  have off : B q t ∉ panel B q i := fun w => by
    have := solid _ w; rw [blank] at this; contradiction
  have eq : t.1 = i := Classical.byContradiction fun d => off (touchPanel B q t d)
  have sx : A.s.1 ≠ i := fun d => ne (eq.trans d.symm)
  have col := hx.symm.trans (solid _ (touchPanel B q A.s sx))
  let v : Slot := (A.s.1,!A.s.2)
  have vx : B q v ≠ B q A.s := (S q).ne (fun e => by
    have d := congrArg Prod.snd e; simp [v] at d)
  have vt : B q v ≠ B q t := fun e => off (e ▸ touchPanel B q v sx)
  exact ok.2 v ((same v vt vx).symm.trans ((solid _ (touchPanel B q v sx)).trans col.symm))

theorem nearToll (S : Simple B) (n : Near B f q i a (B q s)) :
    #(openSlots (view B f q)) ≤ 4 := by
  have si := pinPanel S n.1
  have sub : openSlots (view B f q) ⊆ ({i,s.1} : Finset C) ×ˢ univ := by
    intro v m
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    by_contra out
    simp only [mem_insert,mem_singleton,not_or] at out
    obtain ⟨j,_,off⟩ := exists_mem_notMem_of_card_lt_card
      (show #({i,s.1,v.1} : Finset C) < #(univ : Finset C) by
        have := card_insert_le i ({s.1,v.1} : Finset C)
        have := card_insert_le s.1 ({v.1} : Finset C)
        rw [card_univ,Fintype.card_fin]; simp only [card_singleton] at *; omega)
    simp only [mem_insert,mem_singleton,not_or] at off
    have load (k) (ki : k ≠ i) (ks : k ≠ s.1) : Loaded (view B f q) a k :=
      fun e => n.2.2 _ (touchPanel B q (k,e) ki)
        ((S q).ne (fun h => ks (congrArg Prod.fst h)))
    exact (mem_filter.mp m).2 ⟨j,a,off.2.2,load _ out.1 out.2,load _ off.1 off.2.1⟩
  exact (card_le_card sub).trans (by simp [Ne.symm si])

/-- A threatened wall gives a slide within the exceptional port. -/
theorem nearExit (S : Simple B) (F : Live B f) (A : Visit B f q)
    (G : Live B A.g) (nw : ¬Wall (view B f q)) (nwG : ¬Wall (view B A.g q)) (n : Near B A.g q i a (B q A.s)) :
    #(openSlots (view B f q)) ≤ 4 ∧ Exit A (A.s.1,!A.s.2) := by
  let t : Slot := (A.s.1,!A.s.2)
  have si := pinPanel S n.1
  have mt := touchPanel B q t si
  have diff : B q t ≠ B q A.s := (S q).ne (fun e => by
    have d := congrArg Prod.snd e; simp [t] at d)
  have matchOld (v) (mv : v ∈ panel B q i) (d : v ≠ B q A.s) : f v = some a := by
    obtain ⟨u,rfl⟩ := incident mv
    exact (A.old u d).symm.trans (n.2.2 _ mv d)
  have miss : f (B q A.s) ≠ some a := by
    intro same
    apply nw
    refine wall_iff.mpr ⟨i,a,fun v mv => ?_⟩
    by_cases e : v = B q A.s
    · exact e.symm ▸ same
    exact matchOld v mv e
  have orig : Near B f q i a (B q A.s) := ⟨n.1,miss,matchOld⟩
  have ft := matchOld _ mt diff
  refine ⟨nearToll S orig,nearMoves S F orig si,safeNear S F orig mt diff,
    ?_,a,ft,n.2.2 _ mt diff,nearVeto S G n,?_⟩
  · rintro ⟨_,_,_,d,_⟩
    exact miss ((d A.s.2).trans ((d (!A.s.2)).symm.trans ft))
  intro h step blank
  change h (B q t) = none at blank
  have hx := (step _ (Ne.symm diff)).trans (placed ..)
  obtain ⟨π,p⟩ := G q
  refine ⟨⟨π,p.1,fun v => ?_⟩,?_⟩
  · change h _ ≠ _
    by_cases e : B q v = B q t
    · simp [e,blank]
    by_cases d : B q v = B q A.s
    · rw [S q d,hx]; exact fun w => p.2 t ((n.2.2 _ mt diff).trans w)
    rw [step _ e,putting _ _ _ _ d]; exact p.2 v
  intro w
  obtain ⟨j,b,d⟩ := wall_iff.mp w
  have off : B q t ∉ panel B q j := fun m => by
    have v := d _ m; rw [blank] at v; contradiction
  have omitX : B q A.s ∉ panel B q j := fun m => off (touchPanel B q t (pinPanel S (s := A.s) m))
  apply nwG
  refine wall_iff.mpr ⟨j,b,fun v m => ?_⟩
  have e : v ≠ B q t := by rintro rfl; contradiction
  have ne : v ≠ B q A.s := by rintro rfl; contradiction
  rw [← putting A.g (B q A.s) a _ ne,← step _ e]; exact d _ m

variable [Fintype Q]

noncomputable def exits (A : First B f q) := univ.filter (Exit A.visit)

theorem price (H : Stuck B f) (A : First B f q) (nw : ¬Wall (view B f q)) :
    #(openSlots (view B f q)) ≤ 4 * #(exits A) := by
  have G := A.run.safe H.good
  by_cases n : ∃ i a, Near B A.g q i a (B q A.s)
  · obtain ⟨_,_,v⟩ := n
    obtain ⟨le,e⟩ := nearExit H.simple H.good A.visit G.live nw (fun w => nw (G.keep q w)) v
    have : 0 < #(exits A) := card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    omega
  obtain ⟨a,no⟩ := not_forall.mp
    (show ¬∀ a, Accept B A.g q (B q A.s) a from (distinct H A.run).2.1 q ⟨_,rfl⟩)
  have pin : ¬Mobile (view B f q) A.s.1 := by
    rintro ⟨_,_,p,k,d⟩
    exact d ((vetoPin H.simple (A.visit.intact p) no n).trans
      (vetoPin H.simple (A.visit.intact k) no n).symm)
  obtain ⟨π,p⟩ := H.good q
  rw [← vetoPin H.simple (A.visit.intact p) no n] at no
  have sub : pay (view B f q) (π A.s.1) ⊆ exits A := fun t m =>
    mem_filter.mpr ⟨mem_univ _,hardExit H.simple H.good A.visit p no pin m⟩
  have le := toll p pin
  rw [ite_eq_right (nw),Nat.add_zero] at le
  exact le.trans (Nat.mul_le_mul_left _ (card_le_card sub))

theorem takeExit (H : Stuck B f) (A : First B f q) (m : t ∈ exits A) :
    (∃ n h, Run B f n h (B q t)) ∧ Free B f q (B q t) ∧
      ∀ r, r ≠ q → ¬Wall (view B f r) → ∀ D : First B f r, A.age ≤ D.age →
        ∀ u, B r u = B q t → u ∉ exits D := by
  have e := (mem_filter.mp m).2
  obtain ⟨a,old,copy,veto,localOk⟩ := e.slide
  let x := B q A.s
  let y := B q t
  let h := fun v => if v = y then none else put A.g x a v
  have empty : h y = none := by simp [h]
  have step : Change (put A.g x a) h y := fun v n => by simp [h,n]
  have G := A.run.safe H.good
  have pass := (distinct H A.run).2.2 q a veto
  have good : Safe B A.g h := by
    have all (r) : (∃ π, Legal (view B h r) π) ∧ (Wall (view B h r) → Wall (view B A.g r)) := by
      by_cases ne : r = q
      · subst r
        have Z := localOk h step empty
        exact ⟨Z.1,fun w => (Z.2 w).elim⟩
      have o := pass r ne _ (putting A.g x a) (placed ..)
      obtain ⟨π,p⟩ := o.1
      refine ⟨⟨π,eraseLegal step empty p⟩,fun w => ?_⟩
      by_contra no
      exact (eraseLocal step empty o.1 (fun z => no (o.2 z))).2 w
    exact ⟨fun r => (all r).1,fun r => (all r).2⟩
  have p : Run B f (A.age+1) h (B q t) :=
    .step A.run h y a good copy step empty q veto (fun u d => (H.simple q d).symm ▸ e.untied)
  refine ⟨⟨_,_,p⟩,e.free,?_⟩
  intro r ne nw D le u z hit
  have v := (mem_filter.mp hit).2
  have free := staysFree H.simple G.live (fun w => nw (G.keep r w)) A.run.blank H.good (D.old A.run le)
    v.mobile v.free (z.symm ▸ copy) ((distinct H A.run).2.1 r) (pass r ne)
    (h := h) (by rw [z]; exact step) (by rw [z]; exact empty)
  rw [z] at free
  exact (distinct H p).2.1 r ⟨u,z⟩ free

end Reopen.Door.Clear
