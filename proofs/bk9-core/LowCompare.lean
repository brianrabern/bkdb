import LowExit

/-! At a second row, an effective veto cannot change across a live blank. -/
namespace Reopen.Door.Clear.LowEdge
open Finset Function Joint SimpleGraph
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g h : State W} {q r : Q}
  {x y z : W} {s t u : Slot} {a b i : C} {n : ℕ} {L : SimpleGraph W}

def SameOff (B : Net W Q) (q : Q) (g h : State W) (z : W) :=
  ∀ v, Meets B q v → v ≠ z → g v = h v

theorem SameOff.send (e : SameOff B q g h z) (dry : ¬Wall (view B g q))
    (acc : Accept B g q z a) : Accept B h q z a := by
  intro k ch val
  have eq : view B k q = view B (put g z a) q := by
    funext s
    change k _ = put _ _ _ _
    by_cases d : B q s = z
    · rw [d,val,placed]
    rw [ch _ d,putting _ _ _ _ d,e _ ⟨s,rfl⟩ d]
  have r := acc _ (putting g z a) (placed ..)
  rw [eq]; exact ⟨r.1,fun w => (dry (r.2 w)).elim⟩

theorem SameOff.allow (e : SameOff B q g h z) (G : Valid B g) (v : g z = some a) :
    Accept B h q z a :=
  e.send (G.dry q) (fun k ch val => by
    have eq : k = g := by funext w; by_cases d : w = z; rw [d,val,v]; exact ch _ d
    rw [eq]; exact ⟨G.live q,id⟩)

theorem commonVeto (S : Simple B) (D : Valid B h) (G : Valid B g) (F : Valid B f)
    (eg : SameOff B q g h z) (ef : SameOff B q f h z)
    (v : g z = some a) (u : Meets B q z → f z = some b) (wz : x ≠ z)
    (effect : Meets B q z → ¬Free B h q z)
    (before : ¬Accept B g q x a) (after : ¬Accept B f q x b) : a = b := by
  obtain ⟨s,rfl⟩ : Meets B q x :=
    Classical.byContradiction fun m => before (away G.live m a)
  by_contra impossible
  apply impossible
  have linked : SameOff B q g f z := fun w m d => (eg _ m d).trans (ef _ m d).symm
  by_cases hit : Meets B q z
  case neg =>
    have eq : SameOff B q g f (B q s) := fun w m _ =>
      linked w m (by rintro rfl; contradiction)
    obtain ⟨c,yes⟩ := singleBan S G.live q (B q s)
    have ac : a = c := Classical.byContradiction fun d => before (yes a d)
    exact ac.trans (Classical.byContradiction fun d => after (eq.send (G.dry q) (yes b (Ne.symm d))))
  obtain ⟨t,rfl⟩ := hit
  have ban := effect ⟨t,rfl⟩
  obtain ⟨c,no⟩ := not_forall.mp (show ¬∀ c, Accept B h q (B q t) c from ban)
  have ca : a ≠ c := fun e => no (e ▸ eg.allow G v)
  have cb : b ≠ c := fun e => no (e ▸ ef.allow F (u ⟨_,rfl⟩))
  have pin {k : State W} {d} (K : Valid B k) (e : SameOff B q k h (B q t))
      (m : ¬Accept B k q (B q s) d) {π} (p : Legal (view B k q) π) : π s.1 = d := by
    apply vetoPin S p m
    rintro ⟨i,l,N⟩
    have out : B q t ∉ panel B q i := fun inside =>
      no (e.send (K.dry q) (safeNear S K.live N inside wz.symm c))
    -- A near wall independent of z vetoes the same color on both boards.
    have both {k' : State W} (K' : Valid B k') (e' : SameOff B q k' h (B q t)) :
        ¬Accept B k' q (B q s) l := by
      have eq (y) (my : y ∈ panel B q i) : k' y = k y := by
        have ne : y ≠ B q t := by rintro rfl; contradiction
        exact (e' _ (incident my) ne).trans (e _ (incident my) ne).symm
      exact nearVeto S K'.live ⟨N.1,by rw [eq _ N.1]; exact N.2.1,
        fun y my dy => (eq y my).trans (N.2.2 _ my dy)⟩
    obtain ⟨j,yes⟩ := singleBan S G.live q (B q s)
    obtain ⟨o,ok⟩ := singleBan S F.live q (B q s)
    have aj : a = j := Classical.byContradiction fun d => before (yes a d)
    have lj : l = j := Classical.byContradiction fun d => both G eg (yes l d)
    have bo : b = o := Classical.byContradiction fun d => after (ok b d)
    have lo : l = o := Classical.byContradiction fun d => both F ef (ok l d)
    exact impossible (aj.trans (lj.symm.trans (lo.trans bo.symm)))
  obtain ⟨π,p⟩ := D.live q
  by_cases n : ∃ i d, Near B h q i d (B q t)
  · obtain ⟨i,d,N⟩ := n
    have near {k} (K : Valid B k) (e : SameOff B q k h (B q t)) :
        Near B k q i d (B q t) := by
      have matchAll (w) (m : w ∈ panel B q i) (ne : w ≠ B q t) :=
        (e _ (incident m) ne).trans (N.2.2 _ m ne)
      refine ⟨N.1,fun same => K.dry q (wall_iff.mpr ⟨i,d,fun w m => ?_⟩),matchAll⟩
      by_cases eq : w = B q t
      · exact eq.symm ▸ same
      exact matchAll w m eq
    obtain ⟨ρ,l⟩ := G.live q
    have si : s.1 = i := Classical.byContradiction fun ne =>
      before (safeNear S G.live (near G eg) (touchPanel B q s ne) wz a)
    have ad := (pin G eg before l).symm.trans ((congrArg ρ si).trans (nearPin S (near G eg) l))
    obtain ⟨σ,r⟩ := F.live q
    exact ad.trans (((pin F ef after r).symm.trans ((congrArg σ si).trans (nearPin S (near F ef) r))).symm)
  have keep {k} {d} (e : SameOff B q k h (B q t)) (val : k (B q t) = some d)
      (ne : d ≠ c) : Legal (view B k q) π := by
    refine ⟨p.1,fun w => ?_⟩
    change k _ ≠ _
    by_cases eq : B q w = B q t
    · rw [S q eq,val,vetoPin S p no n]; exact fun h => ne (Option.some.inj h)
    rw [e _ ⟨w,rfl⟩ eq]; exact p.2 w
  exact (pin G eg before (keep eg v ca)).symm.trans (pin F ef after (keep ef (u ⟨_,rfl⟩) cb))

end Reopen.Door.Clear.LowEdge
