import Reverse.Steps

/-! Earliest entrances. We charge a reference neighbour if it belongs to
a critical three-colour obstruction at some earliest entrance. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T E L : Finset V} {x y z p : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

structure Entry (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (p : V) (i : ℕ) (b : Board V) (L : Finset V) : Prop where
  walk : Walk G a i b
  here : p ∈ b.H
  first : ∀ j c, Walk G a j c → p ∈ c.H → i ≤ j
  sub : L ⊆ b.H
  crit : Crit G 3 L

def Charged (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (x : V) : Prop :=
  x ∈ a.H ∧ ¬ Member G a.X x ∧ ∃ p, Member G a.X p ∧ G.Adj x p ∧
    ∃ i b L, Entry G a p i b L ∧ x ∈ L

def Fresh (G : SimpleGraph V) (a : Board V) (x : V) : Prop :=
  x ∈ a.D ∧ ¬ Member G a.X x ∧ Touch G a.X x

def Original (G : SimpleGraph V) (a : Board V) (x : V) : Prop :=
  x ∈ a.D ∧ Member G a.X x

theorem earliest (g : Minimum G) (w : Walk G a j c) (h : p ∈ c.H) :
    ∃ i b L, Entry G a p i b L ∧ i ≤ j := by
  classical
  let P : ℕ → Prop := fun i => ∃ b, Walk G a i b ∧ p ∈ b.H
  have ex : ∃ i, P i := ⟨j,c,w,h⟩
  obtain ⟨b,u,t⟩ := Nat.find_spec ex
  obtain ⟨L,l,m⟩ := exists_crit b.H (u.ready.focus.stable.split.1.not_three g)
  exact ⟨_,b,L,⟨u,t,fun i d r h => Nat.find_min' ex ⟨d,r,h⟩,l,m⟩,Nat.find_min' ex ⟨c,w,h⟩⟩

theorem Entry.last (e : Entry G a p i b L) (h : p ∈ a.D) :
    ∃ j c y, i = j+1 ∧ Walk G a j c ∧ Step G c b y p := by
  cases w : i with
  | zero =>
    have u := w ▸ e.walk
    cases u
    exact False.elim (mem_compl.mp e.here h)
  | succ n =>
    have u : Walk G a (n+1) b := w ▸ e.walk
    cases u with
    | @next n c _ y z v s =>
      have eq : p = z := by
        by_contra no
        have := e.first _ _ v (s.new e.here no)
        omega
      subst z
      exact ⟨_,_,_,rfl,v,s⟩

theorem Entry.rem (e : Entry G a p i b L) (h : p ∈ a.D) : p ∈ removable G b.H 3 := by
  obtain ⟨_,_,_,_,_,s⟩ := e.last h
  exact s.toH

theorem Entry.min_deg (e : Entry G a p i b L) (h : p ∈ a.D) : 3 ≤ degIn G L p := by
  have m := (mem_removable.mp (e.rem h)).2
  apply e.crit.le_degIn
  by_contra n
  exact e.crit.1 (m.mono fun v hv => mem_erase.mpr ⟨by grind,e.sub hv⟩)

theorem Entry.earlier (e : Entry G a p i b L) (h : p ∈ a.D) (hx : x ∈ b.H)
    (ne : x ≠ p) : ∃ j c, j < i ∧ Walk G a j c ∧ x ∈ c.H := by
  obtain ⟨j,c,_,eq,w,s⟩ := e.last h
  exact ⟨j,c,by omega,w,s.new hx ne⟩

theorem Walk.precedes (g : Minimum G) (f : G.CliqueFree 7)
    (w : Walk G a i b) (xo : x ∈ a.D) (hx : x ∈ b.H) (no : ¬ Member G a.X x)
    (pm : Member G a.X p) (adj : G.Adj x p) :
    ∃ j c, j ≤ i ∧ Walk G a j c ∧ p ∈ c.H := by
  induction w with
  | start => exact False.elim (mem_compl.mp hx xo)
  | @next n b c y z u s ih =>
    by_cases ne : x = z
    · subst z
      have v := u.next s
      have m := v.agree.groups
      have r := v.ready.focus.stable.contacts g f s.toH
        (fun t => no (m.member.mpr t)) (m.member.mp pm) adj
      exact ⟨_,c,le_rfl,v,(mem_removable.mp r).1⟩
    obtain ⟨j,d,l,k,t⟩ := ih (s.new hx ne)
    exact ⟨j,d,by omega,k,t⟩

theorem Entry.no_original (e : Entry G a p i b L) (g : Minimum G) (f : G.CliqueFree 7)
    (h : Original G a p) (hx : x ∈ a.D) (n : ¬ Member G a.X x) (adj : G.Adj x p) :
    x ∉ b.H := by
  intro t
  obtain ⟨j,c,l,w,u⟩ := e.earlier h.1 t adj.ne
  obtain ⟨k,d,r,m,v⟩ := w.precedes g f hx u n h.2 adj
  exact (e.first _ _ m v).not_gt (r.trans_lt l)

end BK9.Reverse
