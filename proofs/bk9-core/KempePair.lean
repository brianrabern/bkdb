import WallKempe

/-! The two untouched ports in a forced exchange. -/
namespace Reopen.Door
open Finset Function Joint Relation
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g h : State W} {q r : Q}
  {x y z : W} {s t : Slot} {i j a b c d : C} {π σ : C → C}

structure Bars (B : Net W Q) (f : State W) (q : Q) (π : C → C) (a b : C) : Prop where
  inj : Injective π
  ne : a ≠ b
  both : ∀ i, π i ≠ a → π i ≠ b →
    (∃ e, f (B q (i,e)) = some a) ∧ (∃ e, f (B q (i,e)) = some b)

theorem barsOfSplit (u : SplitAt B f g q) (S : Simple B)
    (ch : Change f g y) (fa : f y = some a) (gb : g y = some b)
    (k : Live B g) (p : Legal (view B f q) π) : Bars B f q π a b := by
  obtain ⟨t,rfl⟩ : Meets B q y := by
    by_contra miss
    exact u ⟨π,p,p.1,fun v => by
      change g (B q v) ≠ _
      rw [ch _ (fun e => miss ⟨v,e⟩)]; exact p.2 v⟩
  obtain ⟨σ,hk⟩ := k q
  obtain ⟨j,ja⟩ := Finite.surjective_of_injective p.1 a
  have tb := u.pin S ch gb p
  have ne : a ≠ b := fun e => p.2 t (by simp [view,fa,tb,e])
  have jt : j ≠ t.1 := fun e => ne (ja.symm.trans (e.symm ▸ tb))
  have fixed := acrossFixed u S ch gb hk (samePair u S ch fa gb p hk ja)
  refine ⟨p.1,ne,fun i ia ib => ?_⟩
  have m := thirdMoves (t := (j,false)) p (u.fixed S ch gb) fixed (Ne.symm jt)
    (show i ≠ t.1 by rintro rfl; contradiction) (by rintro rfl; contradiction)
  rw [← ja,← tb]
  exact ⟨covers p fixed m,covers p (u.fixed S ch gb) m⟩

theorem Bars.keep (D : Bars B f q π a b) (ch : Change f g z)
    (za : f z ≠ some a) (zb : f z ≠ some b) : Bars B g q π a b := by
  refine ⟨D.inj,D.ne,fun i ia ib => ?_⟩
  obtain ⟨⟨e,v⟩,⟨k,w⟩⟩ := D.both i ia ib
  exact ⟨⟨e,(ch _ (by rintro rfl; contradiction)).trans v⟩,
    ⟨k,(ch _ (by rintro rfl; contradiction)).trans w⟩⟩

theorem Bars.retain (D : Bars B f q π a b) (ch : Change f g (B q t))
    (atT : π t.1 = a ∨ π t.1 = b) (S : Simple B) : Bars B g q π a b := by
  refine ⟨D.inj,D.ne,fun i ia ib => ?_⟩
  have off (e) : B q (i,e) ≠ B q t := (S q).ne (fun h => by
    have eq : i = t.1 := congrArg Prod.fst h
    rw [eq] at ia ib; tauto)
  obtain ⟨⟨e,v⟩,⟨k,w⟩⟩ := D.both i ia ib
  exact ⟨⟨e,(ch _ (off e)).trans v⟩,⟨k,(ch _ (off k)).trans w⟩⟩

theorem Bars.confine (D : Bars B f q π a b) (p : Legal (view B f q) σ)
    (pair : π i = a ∨ π i = b) : σ i = a ∨ σ i = b := by
  have inside (j) (h : σ j = a ∨ σ j = b) : π j = a ∨ π j = b := by
    by_contra! n
    obtain ⟨⟨e,v⟩,⟨k,w⟩⟩ := D.both j n.1 n.2
    rcases h with h|h
    · exact p.2 (j,e) (v.trans (congrArg some h.symm))
    exact p.2 (j,k) (w.trans (congrArg some h.symm))
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective p.1 a
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective p.1 b
  have U := inside u (.inl hu)
  have V := inside v (.inr hv)
  have ne := D.ne
  have inj := D.inj
  unfold Injective at inj
  grind

theorem Bars.noNear (D : Bars B f q π a b) (S : Simple B)
    (pair : π t.1 = a ∨ π t.1 = b) : ¬Near B f q i c (B q t) := by
  intro n
  obtain ⟨v,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({a,b,π i} : Finset C) < #(univ : Finset C) by
      have := card_insert_le a ({b,π i} : Finset C)
      have := card_insert_le b ({π i} : Finset C)
      rw [card_univ,Fintype.card_fin]; simp only [card_singleton] at *; omega)
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective D.inj v
  simp only [mem_insert,mem_singleton,not_or] at out
  have ji : j ≠ i := fun e => out.2.2 (congrArg π e)
  have same (e) : f (B q (j,e)) = some c :=
    n.2.2 _ (touchPanel B q (j,e) ji) ((S q).ne (fun h => by
      have eq : j = t.1 := congrArg Prod.fst h
      rw [← eq] at pair; exact pair.elim out.1 out.2.1))
  obtain ⟨⟨e,v⟩,⟨k,w⟩⟩ := D.both j out.1 out.2.1
  exact D.ne (Option.some.inj (v.symm.trans ((same e).trans ((same k).symm.trans w))))

/-- A low of neither color cannot occur at a barred port. -/
theorem Bars.locate (D : Bars B f q π a b)
    (za : f (B q s) ≠ some a) (zb : f (B q s) ≠ some b) : π s.1 = a ∨ π s.1 = b := by
  by_contra! n
  obtain ⟨h,k⟩ := D.both s.1 n.1 n.2
  exact (twoEntries (w := fun e => f (B q (s.1,e))) D.ne h k s.2).elim za zb

theorem Bars.accept (D : Bars B f q π a b) (S : Simple B)
    (l : Live B f) (pair : π t.1 = a ∨ π t.1 = b)
    (da : d ≠ a) (db : d ≠ b) : Accept B f q (B q t) d := by
  intro h ch val
  obtain ⟨σ,p⟩ := l q
  have miss : d ≠ σ t.1 := fun e => (D.confine p pair).elim (fun v => da (e.trans v))
    (fun v => db (e.trans v))
  refine ⟨⟨_,still S p ch (by simp [val,miss])⟩,fun wall => ?_⟩
  by_contra nw
  obtain ⟨i,c,n,_⟩ := creates ch wall nw
  exact D.noNear S pair n

/-- A split clique never objects at the edited row. -/
theorem SplitAt.free (u : SplitAt B f g q) (S : Simple B) (l : Live B f) (k : Live B g)
    (ch : Change f g y) (fa : f y = some a) (gb : g y = some b) : Free B f q y := by
  obtain ⟨t,rfl⟩ := u.contact l ch
  obtain ⟨π,p⟩ := l q
  obtain ⟨σ,v⟩ := k q
  have rev : Change g f (B q t) := fun w n => (ch w n).symm
  have D := barsOfSplit u S ch fa gb k p
  apply freeOfNoNear
  · intro w e
    by_cases hb : w (B q t) = some b
    · exact ⟨_,still S v (g := w) (fun x n => (e x n).trans (rev x n))
        (by rw [hb,u.rev.pin S rev fa v]; simp [Ne.symm D.ne])⟩
    exact ⟨_,still S p e (by rwa [u.pin S ch gb p])⟩
  exact fun _ _ => D.noNear S (.inr (u.pin S ch gb p))

/-- Two different single-row edits requiring a change at the same
clique must be the very same edit. -/
theorem oneCenter (u : SplitAt B f g q) (v : SplitAt B f h q) (S : Simple B)
    (l : Live B f) (k : Live B g) (m : Live B h)
    (ch : Change f g y) (fa : f y = some a) (gb : g y = some b)
    (step : Change f h z) (fc : f z = some c) (hd : h z = some d) :
    y = z ∧ g = h := by
  obtain ⟨t,rfl⟩ := u.contact l ch
  obtain ⟨s,rfl⟩ := v.contact l step
  obtain ⟨π,p⟩ := l q
  obtain ⟨σ,r⟩ := k q
  have D := barsOfSplit u S ch fa gb k p
  obtain ⟨j,ja⟩ := Finite.surjective_of_injective p.1 a
  have tb := u.pin S ch gb p
  have jt : j ≠ t.1 := fun e => D.ne (ja.symm.trans (e.symm ▸ tb))
  have fixed := acrossFixed u S ch gb r (samePair u S ch fa gb p r ja)
  have which (i) (pin : ¬Mobile (view B f q) i) : π i = a ∨ π i = b := by
    by_contra! n
    exact pin (thirdMoves (t := (j,false)) p (u.fixed S ch gb) fixed
      (Ne.symm jt) (fun e => n.2 ((congrArg π e).trans tb)) (fun e => n.1 ((congrArg π e).trans ja)))
  have pair := which _ (v.fixed S step hd)
  obtain ⟨i,ic⟩ := Finite.surjective_of_injective p.1 c
  obtain ⟨τ,o⟩ := m q
  have col := which _ (acrossFixed v S step hd o (samePair v S step fc hd p o ic))
  rw [ic] at col
  have eq := S q (isolated ch p (kempeLocal u S ch fa gb k p) (s := s) pair
    (by rw [fc]; simp [col]))
  subst s
  refine ⟨rfl,funext fun w => ?_⟩
  by_cases n : w = B q t
  · rw [n,gb,hd,← tb,← v.pin S step hd p]
  rw [ch _ n,step _ n]

/-- At either of the two exchanged ports, a second entry outside
the pair faces a genuine veto. -/
theorem SplitAt.blocks (u : SplitAt B f g q) (S : Simple B)
    (l : Live B f) (k : Live B g) (ch : Change f g y)
    (fa : f y = some a) (gb : g y = some b)
    (hit : Meets B q z) (za : f z ≠ some a) (zb : f z ≠ some b) :
    ¬Free B f q z := by
  obtain ⟨t,rfl⟩ := u.contact l ch
  obtain ⟨s,rfl⟩ := hit
  obtain ⟨π,p⟩ := l q
  have D := barsOfSplit u S ch fa gb k p
  have pair := D.locate za zb
  have tb := u.pin S ch gb p
  let w := fun v => if v = B q s then some (π s.1) else f v
  have edit : Change f w (B q s) := fun v n => by simp [w,n]
  have val : w (B q s) = some (π s.1) := by simp [w]
  intro free
  obtain ⟨σ,o⟩ := (free _ w edit val).1
  have E := D.keep edit za zb
  have tn : B q t ≠ B q s := fun e => za (e ▸ fa)
  have atT : σ t.1 = b := (E.confine o (.inr tb)).resolve_left fun e =>
    o.2 t ((edit _ tn).trans (fa.trans (congrArg some e.symm)))
  have same : σ s.1 = π s.1 := by
    rcases pair with v|v
    · have n : s.1 ≠ t.1 := fun e => D.ne (v.symm.trans ((congrArg π e).trans tb))
      exact ((E.confine o (.inl v)).resolve_right fun e => n (o.1 (e.trans atT.symm))).trans v.symm
    rw [p.1 (v.trans tb.symm),atT,tb]
  exact o.2 s (val.trans (congrArg some same.symm))

/-- If a second edit misses the two exchanged vertices or
keeps its row outside the pair, a third color on the center
releases every row at those vertices. -/
theorem SplitAt.releaseThird (u : SplitAt B f g q) (S : Simple B)
    (l : Live B f) (k : Live B g) (ch : Change f g y)
    (fa : f y = some a) (gb : g y = some b)
    (xa : f x ≠ some a) (xb : f x ≠ some b) (hit : Meets B q x)
    {w : State W} (edit : Change f w z) (zy : z ≠ y)
    (za : f z ≠ some a) (zb : f z ≠ some b)
    (spare : ¬Meets B q z ∨ (w z ≠ some a ∧ w z ≠ some b))
    (step : Change w h y) (ha : h y ≠ some a) (hb : h y ≠ some b) :
    Free B h q x := by
  obtain ⟨t,rfl⟩ := u.contact l ch
  obtain ⟨s,rfl⟩ := hit
  obtain ⟨π,p⟩ := l q
  have D := barsOfSplit u S ch fa gb k p
  have tb := u.pin S ch gb p
  have E := (D.keep edit za zb).retain step (.inr tb) S
  have both : Legal (view B h q) π ∧ Legal (view B h q) (Equiv.swap a b ∘ π) := by
    have v := kempeLocal u S ch fa gb k p
    have ok (j : Slot) : h (B q j) ≠ some (π j.1) ∧ h (B q j) ≠ some (Equiv.swap a b (π j.1)) := by
      by_cases eq : B q j = B q t
      · rw [S q eq,tb,Equiv.swap_apply_right]; exact ⟨hb,ha⟩
      rw [step _ eq]
      by_cases e : B q j = z
      · obtain ⟨ma,mb⟩ := spare.resolve_left (fun n => n ⟨j,e⟩)
        rw [e]
        rcases D.locate (s := j) (by rwa [e]) (by rwa [e]) with d|d
        · rw [d,Equiv.swap_apply_left]; exact ⟨ma,mb⟩
        rw [d,Equiv.swap_apply_right]; exact ⟨mb,ma⟩
      rw [edit _ e]
      exact ⟨p.2 j,fun e => v.2 j ((ch _ eq).trans e)⟩
    exact ⟨⟨p.1,fun j => (ok j).1⟩,v.1,fun j => (ok j).2⟩
  have pair := D.locate xa xb
  have mob : Mobile (view B h q) s.1 := by
    refine ⟨_,_,both.1,both.2,?_⟩
    rcases pair with e|e <;> simp [e,D.ne,Ne.symm D.ne]
  exact freeOfNoNear (fun _ => movable S mob) (fun _ _ => E.noNear S pair)

end Reopen.Door
