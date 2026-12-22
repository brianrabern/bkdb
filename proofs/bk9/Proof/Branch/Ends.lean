import Branch.Binding

/-! Endpoints of an oriented high path cut at the fixed vertices. A nonbacktracking continuation in both directions cannot circulate outside triangles. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

inductive Ends (D : Base E) : V → V → V → Prop
  | stop {a b : V} : b ∈ D.fixed → Ends D a b b
  | step {a b c u : V} : b ∉ D.fixed → Rail E b c → a ≠ c → Ends D b c u → Ends D a b u

theorem Ends.eq (r : Rail E a b) (p : D.Ends a b u) (q : D.Ends a b v) : u = v := by
  induction p with
  | stop m =>
    cases q with
    | stop => rfl
    | step n => exact False.elim (n m)
  | step n s ne _ ih =>
    cases q with
    | stop m => exact False.elim (n m)
    | step n' t l k =>
      have eq := Rail.eq D.M.chain r.rev s t ne l
      subst_vars
      exact ih s k

theorem Ends.point (m : b ∈ D.fixed) (p : D.Ends a b u) : b = u := by
  cases p with
  | stop => rfl
  | step n => exact False.elim (n m)

theorem Ends.cross (r : Rail E a b) (p : D.Ends a b u) (q : D.Ends b a v) :
    ∃ c, Rail E u c ∧ D.Ends u c v := by
  induction p with
  | stop => exact ⟨_,r.rev,q⟩
  | step n s ne _ ih => exact ih s (.step n r.rev ne.symm q)

def Link (D : Base E) (u v : V) : Prop :=
  D.Pos u ∧ D.Pos v ∧ (∀ X, D.Good X → u ∈ X → v ∉ X) ∧
    ∃ a b, Rail E a b ∧ D.Ends a b u ∧ D.Ends b a v

theorem Link.rev (p : D.Link u v) : D.Link v u := by
  obtain ⟨m,n,k,a,b,r,s,t⟩ := p
  exact ⟨n,m,fun _ q h l => k _ q l h,b,a,r.rev,t,s⟩

theorem Link.separate (p : D.Link u v) (l : D.Group g) (m : u ∈ g) : v ∉ g := by
  intro n
  obtain ⟨i,a,b⟩ := exists_mem_notMem_of_card_lt_card
    (s := {u,v}) (t := g) (lt_of_le_of_lt card_le_two l.sz)
  obtain ⟨X,q,h⟩ := l.all _ a
  apply p.2.2.1 _ q
  · by_contra k
    exact b (mem_insert.mpr (Or.inl (q.solo l.mem a m h k)))
  by_contra k
  exact b (mem_insert.mpr (Or.inr (mem_singleton.mpr (q.solo l.mem a n h k))))

theorem Link.exit (p : D.Link u v) : ∃ c, Rail E u c ∧ D.Ends u c v := by
  obtain ⟨a,b,r,s,t⟩ := p.2.2.2
  exact s.cross r t

theorem Link.two (p : D.Link u x) (q : D.Link u y) (s : D.Link u z)
    (xy : x ≠ y) (xz : x ≠ z) : y = z := by
  obtain ⟨a,i,k⟩ := p.exit
  obtain ⟨b,j,l⟩ := q.exit
  obtain ⟨c,h,m⟩ := s.exit
  have ab : a ≠ b := by rintro rfl; exact xy (k.eq i l)
  have ac : a ≠ c := by rintro rfl; exact xz (k.eq i m)
  have := Rail.eq D.M.chain i j h ab ac
  subst c
  exact l.eq j m

end Base

theorem stop_advance [Fintype V] (k : Chain E) (bad : V → V → Prop)
    (adv : ∀ {a b}, bad a b → Rail E a b ∧
      ∃ t c, Rail E b t ∧ Rail E t c ∧ a ≠ t ∧ b ≠ c ∧ ¬ Rail E a t ∧ bad t c)
    (h : bad x y) : False := by
  classical
  let S := (univ : Finset (V × V)).filter fun p => bad p.1 p.2
  have get (i : V × V) (m : i ∈ S) : ∃ p : V × V, p ∈ S ∧ Rail E i.2 p.1 ∧
      i.1 ≠ p.1 ∧ i.2 ≠ p.2 := by
    obtain ⟨t,c,l,_,u,v,_,g⟩ := (adv (mem_filter.mp m).2).2
    exact ⟨(t,c),mem_filter.mpr ⟨mem_univ _,g⟩,l,u,v⟩
  have : Nonempty (V × V) := ⟨(x,y)⟩
  choose! f hf using get
  have same (i) (m : i ∈ S) (j) (n : j ∈ S) (e : f i = f j) : i = j := by
    obtain ⟨u,r,a,b⟩ := hf _ m
    obtain ⟨_,s,c,d⟩ := hf _ n
    rw [← e] at s c d
    have eq := Rail.eq k (adv (mem_filter.mp u).2).1 r.rev s.rev b.symm d.symm
    have t := (adv (mem_filter.mp n).2).1.rev
    rw [← eq] at t
    exact Prod.ext (Rail.eq k r (adv (mem_filter.mp m).2).1.rev t a.symm c.symm) eq
  have eq : S.image f = S := eq_of_subset_of_card_le (by
    intro i m
    obtain ⟨j,n,rfl⟩ := mem_image.mp m
    exact (hf _ n).1) (card_image_of_injOn (show Set.InjOn f ↑S from fun _ m _ n => same _ m _ n)).ge
  let T := univ.filter fun v => ∃ a b, bad a b ∧ (v = a ∨ v = b)
  have pair {a b} (m : bad a b) : a ∈ T ∧ b ∈ T :=
    ⟨mem_filter.mpr ⟨mem_univ _,a,b,m,Or.inl rfl⟩,mem_filter.mpr ⟨mem_univ _,a,b,m,Or.inr rfl⟩⟩
  have hi (i) (m : i ∈ T) : High E i := by
    obtain ⟨a,b,p,rfl|rfl⟩ := (mem_filter.mp m).2
    · exact (adv p).1.left
    exact (adv p).1.right
  have two (i) (m : i ∈ T) : Two E T i := by
    obtain ⟨a,b,p,rfl|rfl⟩ := (mem_filter.mp m).2
    · have u : (i,b) ∈ S := mem_filter.mpr ⟨mem_univ _,p⟩
      rw [← eq] at u
      obtain ⟨j,n,e⟩ := mem_image.mp u
      obtain ⟨_,r,_,l⟩ := hf _ n
      rw [e] at r l
      exact ⟨_,(pair (mem_filter.mp n).2).2,b,(pair p).2,l,r.rev.ed,(adv p).1.ed⟩
    obtain ⟨t,c,r,_,n,_,_,l⟩ := (adv p).2
    exact ⟨a,(pair p).1,t,(pair l).1,n,(adv p).1.rev.ed,r.ed⟩
  obtain ⟨r,t,c,l,_,n,_,no,_⟩ := adv h
  exact no ⟨r.left,l.right,k.force r.right r.left l.right r.rev.ed l.ed n T (pair h).2 hi two⟩

end BK9.Branch
