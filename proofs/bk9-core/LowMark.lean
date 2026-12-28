import LowSlide

/-! Two occurrences at mobile ports protect one another even on a long low path. -/
namespace Reopen.Door.Clear.LowEdge
open Finset Function Joint SimpleGraph
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g h : State W} {q r : Q}
  {x y z : W} {s t u : Slot} {a b i : C} {n : ℕ} {L : SimpleGraph W}

structure Pair (B : Net W Q) (g : State W) (q : Q) (t u : Slot) (a : C) : Prop where
  diff : t.1 ≠ u.1
  left : Mobile (view B g q) t.1
  right : Mobile (view B g q) u.1
  one : g (B q t) = some a
  two : g (B q u) = some a

theorem Pair.swap (p : Pair B g q t u a) : Pair B g q u t a :=
  ⟨p.diff.symm,p.right,p.left,p.two,p.one⟩

theorem Pair.free (S : Simple B) (p : Pair B g q t u a) :
    Free B g q (B q t) := by
  apply freeOfNoNear fun _ => movable S p.left
  intro i c N
  have ui : u.1 ≠ i := by
    rintro rfl
    obtain ⟨_,_,l,r,d⟩ := p.right
    exact d ((nearPin S N l).trans (nearPin S N r).symm)
  have ut := (S q).ne (show u ≠ t from fun e => p.diff (congrArg Prod.fst e.symm))
  exact N.2.1 (p.one.trans (p.two.symm.trans (N.2.2 _ (touchPanel B q u ui) ut)))

variable [Fintype W] [Fintype Q] [DecidableRel L.Adj]

theorem Pair.keep (H : Trap B L f) (d : AtHole B L f g x)
    (p : Pair B g q t u a) (pass : Accept B g q x b)
    (copy : g y = some b) (endp : AtHole B L f (slide g x y b) y) :
    Pair B (slide g x y b) q t u a := by
  have G := d.good.live
  have stay {v w} (m : Pair B g q v w a) : B q v ≠ y := by
    rintro rfl
    exact (distinct H endp).veto q ⟨v,rfl⟩
      (staysFree H.simple G (d.good.dry q) d.blank G (fun _ _ => rfl)
        m.left (m.free H.simple) copy ((distinct H d).veto q) pass (cutting _ _) (cutAt ..))
  have hold {v w} (m : Pair B g q v w a) :
      slide g x y b (B q v) = some a ∧ Mobile (view B (slide g x y b) q) v.1 := by
    have off : B q v ≠ x := by intro e; have := m.one; rw [e,d.blank] at this; contradiction
    refine ⟨(cutting _ _ _ (stay m)).trans ((putting _ _ _ _ off).trans m.one),?_⟩
    by_cases near : ∃ i c, Near B g q i c x
    · obtain ⟨j,c,N⟩ := near
      have ne : v.1 ≠ j := by
        rintro rfl
        obtain ⟨_,_,l,r,z⟩ := m.left
        exact z ((nearPin H.simple N l).trans (nearPin H.simple N r).symm)
      have bc : b ≠ c := fun e => nearVeto H.simple G N (e ▸ pass)
      have xy : x ≠ y := by rintro rfl; rw [d.blank] at copy; contradiction
      have N' : Near B (slide g x y b) q j c x := by
        refine ⟨N.1,by simp [slide,cut,xy,bc],?_⟩
        intro w mw wx
        have wy : w ≠ y := by
          rintro rfl
          exact bc (Option.some.inj (copy.symm.trans (N.2.2 _ mw wx)))
        exact (cutting _ _ _ wy).trans ((putting _ _ _ _ wx).trans (N.2.2 _ mw wx))
      obtain ⟨s,rfl⟩ := incident N.1
      exact nearMoves H.simple endp.good.live N' ne
    have keep {π} (l : Legal (view B g q) π) : Legal (view B (slide g x y b) q) π := by
      apply eraseLegal (cutting _ _) (cutAt ..)
      by_cases hit : Meets B q x
      · obtain ⟨s,rfl⟩ := hit
        apply still H.simple l (putting _ _ _)
        obtain ⟨c,no⟩ := not_forall.mp (show ¬∀ c, Accept B g q (B q s) c from
          (distinct H d).veto q ⟨_,rfl⟩)
        rw [placed,vetoPin H.simple l no near]
        exact fun e => no ((Option.some.inj e) ▸ pass)
      refine ⟨l.1,fun z => ?_⟩
      change put _ _ _ _ ≠ _
      rw [putting _ _ _ _ (fun e => hit ⟨z,e⟩)]
      exact l.2 z
    obtain ⟨_,_,j,k,n⟩ := m.left
    exact ⟨_,_,keep j,keep k,n⟩
  exact ⟨p.diff,(hold p).2,(hold p.swap).2,(hold p).1,(hold p.swap).1⟩


theorem Pair.far (H : Trap B L f) (p : Pair B g q t u a) (d : AtHole B L f g x) :
    ¬L.Reachable x (B q t) := by
  intro e
  have step {z} (r : L.Reachable x z) : ∃ h, AtHole B L f h z ∧ Pair B h q t u a := by
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => exact ⟨_,d,p⟩
    | tail _ edge ih =>
      obtain ⟨h,j,k⟩ := ih
      obtain ⟨c,v⟩ := (distinct H j).color _ edge
      have endp := walk H j edge v
      exact ⟨_,endp,k.keep H j ((distinct H j).pass _ edge _ v q) v endp⟩
  obtain ⟨_,k,m⟩ := step e
  have := m.one; rw [k.blank] at this; contradiction

theorem Run.openAt (H : Trap B L f) (p : Run B L f n g x) (eq : B q t = x) :
    ¬Twin (view B f q) t.1 := by
  intro twin
  obtain ⟨j,c,e,l,r⟩ := twin
  have all : Loaded (view B g q) c t.1 ∧ Loaded (view B g q) c j := by
    clear eq
    induction p with
    | start => exact ⟨l,r⟩
    | @step n g x path y a ok copy rule ih =>
      have m := twinMoves (path.atHole H).good.live (show Twin (view B g q) t.1 from ⟨_,_,e,ih.1,ih.2⟩)
      have k := twinMoves (path.atHole H).good.live (show Twin (view B g q) j from ⟨_,_,e.symm,ih.2,ih.1⟩)
      by_cases pass : Accept B g q x a
      · have h (b d) : Pair B g q (t.1,b) (j,d) c := ⟨e.symm,m,k,ih.1 _,ih.2 _⟩
        exact ⟨fun b => ((h b false).keep H (path.atHole H) pass copy ok).one,
          fun d => ((h false d).keep H (path.atHole H) pass copy ok).two⟩
      have unchanged {v : Slot} (T : Twin (view B f q) v.1) (col : g (B q v) = some c) :
          slide g x y a (B q v) = some c := by
        have vy : B q v ≠ y := fun h => rule q pass v h T
        have vx : B q v ≠ x := by intro h; rw [h,path.blank] at col; contradiction
        exact (cutting _ _ _ vy).trans ((putting _ _ _ _ vx).trans col)
      exact ⟨fun b => unchanged (v := (t.1,b)) ⟨_,_,e,l,r⟩ (ih.1 _),
        fun d => unchanged (v := (j,d)) ⟨_,_,e.symm,r,l⟩ (ih.2 _)⟩
  have v : g (B q t) = some c := all.1 _
  rw [eq,p.blank] at v; contradiction

end Reopen.Door.Clear.LowEdge
