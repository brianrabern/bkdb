import Reverse.Eliminate

/-! Up to the first removable member of a reference set, none of its
ordinary neighbours can move. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L : Finset V} {x y z p : V}
  {a b c d : Board V} {i j : ℕ}

def Quiet (G : SimpleGraph V) (a b : Board V) (T : Finset V) :=
  T ⊆ b.H ∧ ∀ x ∈ T, ∀ v, ¬ Member G a.X v → G.Adj x v → (v ∈ a.H ↔ v ∈ b.H)

structure First (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (T : Finset V) (i : ℕ) (b : Board V) : Prop where
  walk : Walk G a i b
  prior : ∀ j c, Walk G a j c → ∀ x ∈ T, x ∈ removable G c.H 3 → i ≤ j
  old : T ⊆ a.H
  hits : ∃ x ∈ T, x ∈ removable G b.H 3

theorem Walk.old (w : Walk G a i b) (init : x ∈ a.H) (n : x ∉ b.H) :
    ∃ j c, Walk G a j c ∧ x ∈ removable G c.H 3 := by
  induction w with
  | start => contradiction
  | @next _ b c y z w s ih =>
    by_cases e : x = y
    · exact ⟨_,_,w,e ▸ s.fromH⟩
    exact ih (fun h => n (s.old h e))

theorem first_exists (w : Walk G a i b) (s : T ⊆ a.H) (xT : x ∈ T) (n : x ∉ b.H) :
    ∃ k d, First G a T k d := by
  classical
  let P := fun k => ∃ d, Walk G a k d ∧ ∃ v ∈ T, v ∈ removable G d.H 3
  obtain ⟨j,c,u,r⟩ := w.old (s xT) n
  have ex : ∃ k, P k := ⟨j,c,u,x,xT,r⟩
  obtain ⟨d,t,h⟩ := Nat.find_spec ex
  exact ⟨_,d,t,fun j c l v p m => Nat.find_min' ex ⟨c,l,v,p,m⟩,s,h⟩

theorem Stable.follows {v : V} (s : Stable G b.D b.X) (g : Minimum G) (f : G.CliqueFree 7)
    (r : v ∈ removable G b.H 3) (m : ¬ Member G b.X v)
    (h : x ∈ b.H) (e : G.Adj x v) : x ∈ removable G b.H 3 :=
  low_propagates (s.split.1.not_three g) r (s.low g f r m).1.le h e.symm

theorem First.quiet (k : First G a T i b) (g : Minimum G) (f : G.CliqueFree 7)
    (u : Walk G a j c) (l : j < i) : Quiet G a c T := by
  induction u with
  | start => exact ⟨k.old,fun _ _ _ _ _ => Iff.rfl⟩
  | @next n c d y z u s ih =>
    obtain ⟨sub,stay⟩ := ih (by omega)
    have t : T ⊆ d.H := by
      intro v hv
      apply s.old (sub hv)
      rintro rfl
      have := k.prior _ _ u v hv s.fromH
      omega
    refine ⟨t,fun x hx v m e => (stay x hx v m e).trans ⟨fun h => s.old h ?_,fun h => s.new h ?_⟩⟩
    · rintro rfl
      have no := mt (u.agree.groups.member (x := v)).mpr m
      have r := Stable.follows (b := c) u.ready.focus.stable g f s.fromH no (sub hx) e
      have := k.prior _ _ u x hx r
      omega
    · rintro rfl
      have w := u.next s
      have no := mt (w.agree.groups.member (x := v)).mpr m
      have r := Stable.follows (b := d) w.ready.focus.stable g f s.toH no (t hx) e
      exact l.not_ge (k.prior _ _ w x hx r)

theorem First.intact (k : First G a T i b) (g : Minimum G) (f : G.CliqueFree 7) :
    T ⊆ b.H ∧ ∀ x ∈ T, ∀ v ∈ a.H, ¬ Member G a.X v → G.Adj x v → v ∈ b.H := by
  have u := k.walk
  cases u with
  | start => exact ⟨k.old,fun _ _ _ h _ _ => h⟩
  | @next n c d y z u s =>
    obtain ⟨sub,stay⟩ := k.quiet g f u (by omega)
    constructor
    · intro v hv
      apply s.old (sub hv)
      rintro rfl
      have := k.prior _ _ u v hv s.fromH
      omega
    intro x hx v h m e
    apply s.old ((stay x hx v m e).mp h)
    rintro rfl
    have no := mt (u.agree.groups.member (x := v)).mpr m
    have r := Stable.follows (b := c) u.ready.focus.stable g f s.fromH no (sub hx) e
    have := k.prior _ _ u x hx r
    omega

end BK9.Reverse
