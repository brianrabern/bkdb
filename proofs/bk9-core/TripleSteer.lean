import TripleKempe
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! Move the third entries of rows with a stationary agreeing pair. -/
namespace TripleKempe.Steer
open Relation Finset
variable {G R : Type} {S : System G R} {r : R} {f h : Coloring G}

/-- In each retained row choose a pair that will stay put.
The remaining entry controls the link between that pair. -/
structure Frame (S : System G R) (r : R) (f : Coloring G) where
  a : R → C
  b : R → C
  c : R → C
  ab : ∀ s, s ≠ r → a s ≠ b s
  ac : ∀ s, s ≠ r → a s ≠ c s
  bc : ∀ s, s ≠ r → b s ≠ c s
  eq : ∀ s, s ≠ r → read S f s (a s) = read S f s (b s)
  rainbow : Function.Injective (read S f r)

variable (F : Frame S r f)

def Stays (F : Frame S r f) (h : Coloring G) :=
  (∀ j, h (S.group r j) = f (S.group r j)) ∧
  ∀ s, s ≠ r → h (S.group s (F.a s)) = f (S.group s (F.a s)) ∧
    h (S.group s (F.b s)) = f (S.group s (F.b s))

theorem safe (fixed : Stays F h) (s : R) (hs : s ≠ r) : Good S h s := by
  intro inj
  refine F.ab s hs (inj ?_)
  unfold read
  rw [(fixed.2 s hs).1,(fixed.2 s hs).2]
  exact F.eq s hs

theorem links (fixed : Stays F h) {s : R} {z : C} {u v : G}
    (e : Link S h s z u v) :
    s ≠ r ∧ read S f s (F.a s) ≠ z ∧ read S h s (F.c s) = z ∧
    ((u = S.group s (F.a s) ∧ v = S.group s (F.b s)) ∨
     (u = S.group s (F.b s) ∧ v = S.group s (F.a s))) := by
  have hs : s ≠ r := by
    rintro rfl
    have a : read S h s = read S f s := by funext j; unfold read; rw [fixed.1 j]
    exact avoids_defect _ _ e (a.symm ▸ F.rainbow)
  obtain ⟨i,j,k,ne,rfl,rfl,eq,nz,hk⟩ := e
  have e1 : read S h s (F.a s) = read S f s (F.a s) := by unfold read; rw [(fixed.2 s hs).1]
  have e2 : read S h s (F.a s) = read S h s (F.b s) := by
    rw [e1,F.eq s hs]
    unfold read
    rw [(fixed.2 s hs).2]
  have diff : i ≠ k := by rintro rfl; contradiction
  have diff' : j ≠ k := by rintro rfl; exact nz (eq.trans hk)
  have all (a b c w : C) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      w = a ∨ w = b ∨ w = c := by revert a b c w; decide
  have p := all i j k (F.a s) ne diff diff'
  have q := all i j k (F.b s) ne diff diff'
  have m := all (F.a s) (F.b s) (F.c s) k (F.ab s hs) (F.ac s hs) (F.bc s hs)
  have ab := F.ab s hs
  grind

def Move (S : System G R) (r : R) (f h : Coloring G) :=
  (∀ s, s ≠ r → Good S h s) ∧
  ∃ z a b : C, ∃ u : G, z ≠ a ∧ z ≠ b ∧ a ≠ b ∧ h = change S f z a b u

/-- A desired location for z on each triangle. On stationary triangles
that location must be the old one. -/
def Ready (F : Frame S r f) (z : C) (p : G → C) :=
  (∀ j, f (S.group r j) (p (S.group r j)) = z) ∧
  ∀ s, s ≠ r → f (S.group s (F.a s)) (p (S.group s (F.a s))) = z ∧
    f (S.group s (F.b s)) (p (S.group s (F.b s))) = z

theorem place [Fintype G] (z : C) (p : G → C) (ok : Ready F z p) :
    ∃ h, ReflTransGen (Move S r) f h ∧ Stays F h ∧ ∀ g, h g (p g) = z := by
  classical
  suffices ∀ t : Finset G, ∃ h, ReflTransGen (Move S r) f h ∧ Stays F h ∧
      ∀ g ∈ t, h g (p g) = z by
    obtain ⟨h,q,a,b⟩ := this univ
    exact ⟨h,q,a,fun g => b g (mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨f,.refl,⟨fun _ => rfl,fun _ _ => ⟨rfl,rfl⟩⟩,by simp⟩
  | @insert g t out ih =>
    obtain ⟨h,q,a,b⟩ := ih
    by_cases done : h g (p g) = z
    · exact ⟨h,q,a,by simpa only [forall_mem_insert] using And.intro done b⟩
    have d (i : C) : S.group r i ≠ g := by
      intro e
      apply done
      rw [← e,a.1]
      exact ok.1 i
    have both (s : R) (hs : s ≠ r) :
        S.group s (F.a s) ≠ g ∧ S.group s (F.b s) ≠ g := by
      constructor
      · intro e
        apply done
        rw [← e,(a.2 s hs).1]
        exact (ok.2 s hs).1
      · intro e
        apply done
        rw [← e,(a.2 s hs).2]
        exact (ok.2 s hs).2
    obtain ⟨w,wz,wp⟩ := (show ∀ x y : C, ∃ w : C, w ≠ x ∧ w ≠ y from by decide) z (h g (p g))
    have isolated (v : G) (path : ReflTransGen (Step S h w) g v) : v = g := by
      induction path with
      | refl => rfl
      | tail _ edge ih =>
        obtain ⟨s,e⟩ := edge
        obtain ⟨hs,_,_,ee⟩ := links F a e
        have := both s hs
        grind
    let k := change S h w (h g (p g)) z g
    have other (v : G) (ne : v ≠ g) : k v = h v := by
      simp [k,change,mt (isolated v) ne]
    have stay : Stays F k := by
      refine ⟨fun j => (other _ (d j)).trans (a.1 j),fun s hs => ?_⟩
      exact ⟨(other _ (both s hs).1).trans (a.2 s hs).1,
        (other _ (both s hs).2).trans (a.2 s hs).2⟩
    refine ⟨k,q.tail ⟨safe F stay,w,_,_,g,wp,wz,done,rfl⟩,stay,?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · simp [k,change,ReflTransGen.refl]
    rw [other u (by rintro rfl; contradiction)]
    exact b u hu


def Crosses (F : Frame S r f) (cut : G → Bool) (z : C) (s : R) :=
  s ≠ r ∧ cut (S.group s (F.a s)) ≠ cut (S.group s (F.b s)) ∧ read S f s (F.a s) ≠ z

/-- The selected port receiving z is clear of the crossing rows.
After steering, a single exchange completes the repair. -/
theorem repair [Fintype G] (cut : G → Bool) (i j k : C)
    (apart : cut (S.group r i) ≠ cut (S.group r j))
    (ik : i ≠ k) (jk : j ≠ k)
    (p : G → C) (ok : Ready F (read S f r k) p)
    (clear : ∀ s, Crosses F cut (read S f r k) s →
      p (S.group s (F.c s)) ≠ S.port s (F.c s)) :
    ∃ h, ReflTransGen (Move S r) f h ∧ ∀ s, Good S h s := by
  classical
  let z := read S f r k
  obtain ⟨h,q,a,t⟩ := place F z p ok
  have old (l : C) : read S h r l = read S f r l := by unfold read; rw [a.1]
  have no (v : G) (path : ReflTransGen (Step S h z) (S.group r i) v) :
      cut (S.group r i) = cut v := by
    induction path with
    | refl => rfl
    | tail _ edge ih =>
      obtain ⟨s,e⟩ := edge
      obtain ⟨hs,nz,eq,x⟩ := links F a e
      have hit := (h (S.group s (F.c s))).injective ((t _).trans eq.symm)
      have avoid : cut (S.group s (F.a s)) = cut (S.group s (F.b s)) := by
        by_contra cross
        exact clear s ⟨hs,cross,nz⟩ hit
      grind
  have miss := mt (no (S.group r j)) apart
  have ij : i ≠ j := by rintro rfl; contradiction
  let m := change S h z (read S f r i) (read S f r j) (S.group r i)
  have zi := F.rainbow.ne (Ne.symm ik)
  have zj := F.rainbow.ne (Ne.symm jk)
  have good (s) (hs : s ≠ r) : Good S m s :=
    preserves S h zi zj _ (safe F a s hs)
  refine ⟨m,q.tail ⟨good,z,_,_,_,zi,zj,F.rainbow.ne ij,rfl⟩,?_⟩
  intro s
  by_cases hs : s = r
  · subst s
    intro inj
    apply ij
    apply inj
    have x := old i
    have y := old j
    unfold read at x y
    simp only [m,read,change,ite_eq_left ReflTransGen.refl,ite_eq_right miss,Equiv.trans_apply,x,y,
      Equiv.swap_apply_left]
  exact good s hs


/-- No repair forces an entire triangle of demands whenever the third
entries of the crossing rows may all move. -/
def Free (F : Frame S r f) (u : G) :=
  (∀ j, S.group r j ≠ u) ∧
  ∀ s, s ≠ r → S.group s (F.a s) ≠ u ∧ S.group s (F.b s) ≠ u

theorem blocked [Fintype G] (cut : G → Bool) (i j k : C)
    (apart : cut (S.group r i) ≠ cut (S.group r j))
    (ik : i ≠ k) (jk : j ≠ k)
    (mobile : ∀ s, Crosses F cut (read S f r k) s → Free F (S.group s (F.c s)))
    (trap : ¬ ∃ h, ReflTransGen (Move S r) f h ∧ ∀ s, Good S h s) :
    ∃ u, ∀ p : C, ∃ s, Crosses F cut (read S f r k) s ∧
      S.group s (F.c s) = u ∧ S.port s (F.c s) = p := by
  classical
  by_contra! none
  choose avoid ha using none
  let z := read S f r k
  let p (u : G) := if Free F u then avoid u else (f u).symm z
  have stat (u : G) (h : ¬ Free F u) : f u (p u) = z := by simp [p,h]
  apply trap
  apply repair F cut i j k apart ik jk p
  · exact ⟨fun l => stat _ (fun w => w.1 l rfl),fun s hs =>
      ⟨stat _ (fun w => (w.2 s hs).1 rfl),stat _ (fun w => (w.2 s hs).2 rfl)⟩⟩
  intro s hs
  simp only [p,ite_eq_left (mobile s hs)]
  exact Ne.symm (ha _ s hs rfl)

section Pattern
variable (hit : R → Prop) (label : R → G × C) (col : R → C)

def Covers (hit : R → Prop) (label : R → G × C) (col : R → C) (z : C) (g : G) :=
  ∀ p, ∃ s, hit s ∧ label s = (g,p) ∧ col s ≠ z

private theorem one_guard {x y z : C} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (one : ∀ a b, hit a → hit b → col a = x → col b = x → a = b)
    (two : ∀ a b c, hit a → hit b → hit c → col a = y → col b = y → col c = y →
      a = b ∨ a = c ∨ b = c)
    {g : G} (block : Covers hit label col z g) :
    ∃ s p, hit s ∧ col s = x ∧ label s = (g,p) ∧
      ∀ q, q ≠ p → ∃ u, hit u ∧ col u = y ∧ label u = (g,q) := by
  choose row he lab other using block
  have cases' (q : C) : col (row q) = x ∨ col (row q) = y :=
    (show ∀ a b c d : C, a ≠ b → a ≠ c → b ≠ c → d ≠ c → d = a ∨ d = b by decide)
      x y z _ xy xz yz (other q)
  have inj : Function.Injective row := fun {a b} eq =>
    (Prod.mk.inj ((lab a).symm.trans ((congrArg label eq).trans (lab b)))).2
  have someX : ∃ p, col (row p) = x := by
    by_contra! all
    have Y (q) := (cases' q).resolve_left (all q)
    rcases two _ _ _ (he 0) (he 1) (he 2) (Y 0) (Y 1) (Y 2) with e|e|e
    all_goals have := inj e; contradiction
  obtain ⟨p,hp⟩ := someX
  refine ⟨row p,p,he p,hp,lab p,fun q ne => ⟨row q,he q,?_,lab q⟩⟩
  exact (cases' q).resolve_left (fun eq => ne (inj (one _ _ (he q) (he p) eq hp)))

/-- With just one use left at x and two at y,z, obstructions for
both targets must be on the same triangle with the same x-port. -/
theorem five {x y z : C} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (one : ∀ a b, hit a → hit b → col a = x → col b = x → a = b)
    (two : ∀ w, ∀ a b c, hit a → hit b → hit c → col a = w → col b = w → col c = w →
      a = b ∨ a = c ∨ b = c)
    {u v : G} (bu : Covers hit label col z u) (bv : Covers hit label col y v) :
    u = v ∧ ∃ s p, hit s ∧ col s = x ∧ label s = (u,p) ∧
      ∀ q, q ≠ p → (∃ a, hit a ∧ col a = y ∧ label a = (u,q)) ∧
        (∃ b, hit b ∧ col b = z ∧ label b = (u,q)) := by
  obtain ⟨s,p,h,c,e,m⟩ := one_guard hit label col xy xz yz one (two y) bu
  obtain ⟨t,q,k,d,w,n⟩ := one_guard hit label col xz xy (Ne.symm yz) one (two z) bv
  obtain rfl := one s t h k c d
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.symm.trans w)
  exact ⟨rfl,s,p,h,c,e,fun j ne => ⟨m j ne,n j ne⟩⟩
end Pattern
#print axioms repair
#print axioms blocked
#print axioms five
end TripleKempe.Steer
