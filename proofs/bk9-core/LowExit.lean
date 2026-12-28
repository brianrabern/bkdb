import LowMark

/-! Two first visits cannot claim the same low component. -/
namespace Reopen.Door.Clear.LowEdge
open Finset Function Joint SimpleGraph
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g h : State W} {q r : Q}
  {x y z : W} {s t u : Slot} {a b i : C} {n : ℕ} {L : SimpleGraph W}

variable [Fintype W]

structure First (B : Net W Q) (L : SimpleGraph W) (f : State W) (q : Q) where
  age : ℕ
  g : State W
  s : Slot
  run : Run B L f age g (B q s)
  least : ∀ k h t, Run B L f k h (B q t) → age ≤ k

def First.visit (A : First B L f q) : Visit B f q :=
  ⟨A.g,A.s,A.run.blank,fun t ne =>
    A.run.untouched ne (fun k h p => A.least k h t p)⟩

def Paid (A : First B L f q) (t : Slot) :=
  Exit A.visit t ∧ ∃ u a, Pair B f q t u a

theorem partner {d : Board} {π} (ok : Legal d π) (j : C) :
    ∃ k, k ≠ j ∧ Mobile d k := by
  obtain ⟨D,sz,_,m⟩ := Fork.mobile (choices _ _) (diag ok) (wide ok)
  obtain ⟨k,h,e⟩ := exists_mem_notMem_of_card_lt_card
    (show #({j} : Finset C) < #D by simp; omega)
  obtain ⟨τ,inj,fit,b⟩ := m k h
  exact ⟨k,by simpa using e,_,π ∘ τ,ok,⟨ok.1.comp inj,fun v => (mem_filter.mp (fit v.1)).2 v.2⟩,
      fun e => b (ok.1 e.symm)⟩

variable [Fintype Q] [DecidableRel L.Adj]

theorem price (H : Trap B L f) (A : First B L f q) :
    (∃ t, Paid A t ∧ #(openSlots (view B f q)) ≤ 4) ∨
    ∃ t u a, Paid A t ∧ Paid A u ∧ t.1 ≠ u.1 ∧
      (∃ π, Legal (view B f q) π ∧ π A.s.1 = a ∧ ¬Mobile (view B f q) A.s.1) ∧
      Single (view B f q) a t.1 t.2 ∧ Single (view B f q) a u.1 u.2 := by
  have G := A.run.atHole H
  have S := H.simple
  have F := H.good.live
  have nw := H.good.dry q
  obtain ⟨π,p⟩ := F q
  by_cases n : ∃ i a, Near B A.g q i a (B q A.s)
  · obtain ⟨i,a,N⟩ := n
    obtain ⟨le,e⟩ := nearExit S F A.visit G.good.live nw (G.good.dry q) N
    let t : Slot := (A.s.1,!A.s.2)
    have matchOld (v : Slot) (vi : v.1 ≠ i) (d : v ≠ A.s) : f (B q v) = some a :=
      (A.visit.old v ((S q).ne d)).symm.trans (N.2.2 _ (touchPanel B q v vi) ((S q).ne d))
    obtain ⟨k,ne,m⟩ := partner p A.s.1
    have ki : k ≠ i := by
      rintro rfl
      obtain ⟨_,_,l,r,d⟩ := m
      exact d ((nearPin S N (A.visit.intact l)).trans (nearPin S N (A.visit.intact r)).symm)
    exact .inl ⟨t,⟨e,(k,false),a,ne.symm,e.mobile,m,
      matchOld t (pinPanel S (s := A.s) N.1) (fun h => by have := congrArg Prod.snd h; simp [t] at this),
      matchOld _ ki (fun h => ne (congrArg Prod.fst h))⟩,le⟩
  obtain ⟨a,no⟩ := not_forall.mp (show ¬∀ a, Accept B A.g q (B q A.s) a from
    (distinct H G).veto q ⟨_,rfl⟩)
  have pin : ¬Mobile (view B f q) A.s.1 := by
    rintro ⟨_,_,l,r,d⟩
    exact d ((vetoPin S (A.visit.intact l) no n).trans (vetoPin S (A.visit.intact r) no n).symm)
  have eq : π A.s.1 = a := vetoPin S (A.visit.intact p) no n
  subst a
  let P := pay (view B f q) (π A.s.1)
  have paid (v) (h : v ∈ P) : Paid A v := by
    have e := hardExit S F A.visit p no pin h
    obtain ⟨k,ne,m⟩ := partner p v.1
    obtain ⟨d,ev⟩ := covers p pin m
    exact ⟨e,(k,d),_,ne.symm,e.mobile,m,(mem_filter.mp h).2.2.1,ev⟩
  obtain ⟨t,mt⟩ := card_pos.mp (show 0 < #P from (exitCount p pin).2.1 nw)
  by_cases few : #P ≤ 1
  · have le := toll p pin
    rw [ite_eq_right nw] at le
    exact .inl ⟨_,paid t mt,by unfold P at few; omega⟩
  obtain ⟨u,m,d⟩ := exists_mem_notMem_of_card_lt_card (show #({t} : Finset Slot) < #P by simp; omega)
  exact .inr ⟨t,u,_,paid t mt,paid u m,fun e => d (mem_singleton.mpr (payInj m mt e.symm)),
    ⟨π,p,rfl,pin⟩,(mem_filter.mp mt).2.2,(mem_filter.mp m).2.2⟩

theorem issue (H : Trap B L f) (A : First B L f q) (e : Paid A t) :
    ∃ a, A.g (B q t) = some a ∧ ¬Accept B A.g q (B q A.s) a ∧
      Run B L f (A.age+1) (slide A.g (B q A.s) (B q t) a) (B q t) := by
  obtain ⟨a,_,copy,veto,localOk⟩ := e.1.slide
  let x := B q A.s
  let y := B q t
  let h := slide A.g x y a
  have D := distinct H (A.run.atHole H)
  have F := (A.run.atHole H).good
  have all (r) : (∃ π, Legal (view B h r) π) ∧ ¬Wall (view B h r) := by
    by_cases ne : r = q
    · subst r; exact localOk h (cutting _ _) (cutAt ..)
    have o := D.cross q a veto r ne _ (putting A.g x a) (placed ..)
    exact eraseLocal (cutting _ _) (cutAt ..) o.1 (fun w => F.dry r (o.2 w))
  have P : Proper L (put A.g x a) :=
    properPut F.proper fun z d v => veto (D.pass _ d _ v q)
  have ok : Ready B L h := ⟨⟨fun r => (all r).1,fun r => (all r).2⟩,properCut P y⟩
  refine ⟨a,copy,veto,.step A.run y a ((A.run.atHole H).shift copy ok) copy ?_⟩
  intro r no u eq
  have rq : r = q := Classical.byContradiction fun ne => no (D.cross _ _ veto r ne)
  subst r
  exact (H.simple q eq).symm ▸ e.1.untied

theorem separate (H : Trap B L f) (A : First B L f q) (D : First B L f r)
    (ne : r ≠ q) (le : A.age ≤ D.age) (e : Paid A t) (m : Paid D u) :
    ¬L.Reachable (B q t) (B r u) := by
  obtain ⟨v,c,P⟩ := m.2
  have intact {k h w} (p : Run B L f k h w) (early : k ≤ D.age) : Pair B h r u v c := by
    induction p with
    | start => exact P
    | @step n g x path y a ok copy _ ih =>
      have off : ¬Meets B r x := by
        rintro ⟨z,rfl⟩
        have := D.least _ _ z path
        omega
      exact (ih (by omega)).keep H (path.atHole H) (away (path.atHole H).good.live off a) copy ok
  obtain ⟨a,col,no,p⟩ := issue H A e
  have pass := (distinct H (A.run.atHole H)).cross _ _ no r ne
  exact ((intact A.run le).keep H (A.run.atHole H) pass col (p.atHole H)).far H (p.atHole H)

end Reopen.Door.Clear.LowEdge
