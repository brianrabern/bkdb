import Branch.Side

/-! A minimum-degree-two set through a specified high vertex must contain its triangle. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}


theorem Chain.force (k : Chain E) (u : High E h) (v : High E x) (w : High E y)
    (p : OAdj E h x) (q : OAdj E h y) (ne : x ≠ y)
    (S : Finset V) (m : h ∈ S) (hi : ∀ a ∈ S, High E a) (d : ∀ a ∈ S, Two E S a) :
    OAdj E x y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc⟩ := k.cycles S ⟨h,m⟩ hi d
    have hit (i j : V) (ri : High E i) (rj : High E j) (l : OAdj E h i)
        (r : OAdj E h j) (t : OAdj E i j) : OAdj E x y := by
      have ends (z) (rz : High E z) (e : OAdj E h z) : z = i ∨ z = j := by
        by_contra! no
        exact k.two u rz ri rj e l r no.1 no.2 t.1
      rcases ends _ v p with rfl|rfl <;> rcases ends _ w q with eq|eq
      · exact False.elim (ne eq.symm)
      · rwa [eq]
      · rw [eq]
        exact t.symm
      · exact False.elim (ne eq.symm)
    by_cases na : h = a
    · subst a
      exact hit _ _ (hi _ mb) (hi _ mc) ab ac bc
    by_cases nb : h = b
    · subst b
      exact hit _ _ (hi _ ma) (hi _ mc) ab.symm bc ac
    by_cases nc : h = c
    · subst c
      exact hit _ _ (hi _ ma) (hi _ mb) ac.symm bc.symm ab
    let R := S \ {a,b,c}
    have sub : R ⊆ S := sdiff_subset
    refine ih R ⟨sub,fun l => (mem_sdiff.mp (l ma)).2 (by simp)⟩
      (mem_sdiff.mpr ⟨m,by simp [na,nb,nc]⟩) (fun i mi => hi _ (sub mi)) ?_
    intro i mi
    have l := (mem_sdiff.mp mi).2
    simp only [mem_insert,mem_singleton,not_or] at l
    have keep (j) (mj : j ∈ S) (e : OAdj E i j) : j ∈ R := by
      refine mem_sdiff.mpr ⟨mj,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl)
      · exact k.two (hi _ ma) (hi _ (sub mi)) (hi _ mb) (hi _ mc) e.symm ab ac l.2.1 l.2.2 bc.1
      · exact k.two (hi _ mb) (hi _ (sub mi)) (hi _ ma) (hi _ mc) e.symm ab.symm bc l.1 l.2.2 ac.1
      exact k.two (hi _ mc) (hi _ (sub mi)) (hi _ ma) (hi _ mb) e.symm ac.symm bc.symm l.1 l.2.1 ab.1
    obtain ⟨j,mj,z,mz,n,s,t⟩ := d _ (sub mi)
    exact ⟨j,keep _ mj s,z,keep _ mz t,n,s,t⟩

namespace Fork
variable (f : Fork E T x y) {a b c w : V}
include f
local notation "J" => ident E T x y

theorem outside (S : Finset V) (hi : ∀ a ∈ S, High J a)
    (d : ∀ a ∈ S, Two J S a) : x ∉ S := by
  intro m
  obtain ⟨h,mh,hh⟩ := f.high
  obtain ⟨a,ma,b,mb,ne,p,q⟩ := d x m
  let R := insert h (insert y S)
  have sub : S ⊆ R := fun _ l => mem_insert_of_mem (mem_insert_of_mem l)
  have ri (i) (mi : i ∈ R) : High E i := by
    simp only [R,mem_insert] at mi
    rcases mi with rfl|rfl|mi
    · exact hh
    · exact f.hy
    exact f.hi (hi _ mi)
  have split := f.split (hi _ m) (hi _ ma) (hi _ mb) p q ne
  have ox : ∃ t ∈ S, t ≠ x ∧ OAdj E x t := by
    rcases split with s|s
    · exact ⟨a,ma,p.1.symm,s.1⟩
    exact ⟨b,mb,q.1.symm,s.1⟩
  have oy : ∃ t ∈ S, t ≠ x ∧ OAdj E y t := by
    rcases split with s|s
    · exact ⟨b,mb,q.1.symm,s.2⟩
    exact ⟨a,ma,p.1.symm,s.2⟩
  have rm : h ∈ R := mem_insert_self ..
  have ry : y ∈ R := mem_insert_of_mem (mem_insert_self ..)
  apply f.miss
  refine (f.M.chain.force hh f.hx f.hy (f.ex _ mh) (f.ey _ mh) f.ne R rm ri ?_).2
  intro i mi
  simp only [R,mem_insert] at mi
  rcases mi with rfl|rfl|mi
  · exact ⟨x,sub m,y,ry,f.ne,f.ex _ mh,f.ey _ mh⟩
  · obtain ⟨t,l,n,e⟩ := oy
    exact ⟨t,sub l,h,rm,fun eq => (f.back (hi _ l).1 n).2.1 (eq ▸ mh),e,(f.ey _ mh).symm⟩
  by_cases n : i = x
  · subst i
    obtain ⟨t,l,n,e⟩ := ox
    exact ⟨t,sub l,h,rm,fun eq => (f.back (hi _ l).1 n).2.1 (eq ▸ mh),e,(f.ex _ mh).symm⟩
  obtain ⟨j,mj,z,mz,jz,ij,iz⟩ := d _ mi
  have swap (t) (mt : t ∈ S) (nt : t ≠ x) (it : OAdj J i t) (ix : OAdj J i x) :
      Two E R i := by
    rcases f.side (hi _ m) ix.symm with e|e
    · exact ⟨t,sub mt,x,sub m,nt,old n nt it,e.symm⟩
    exact ⟨t,sub mt,y,ry,(f.back (hi _ mt).1 nt).2.2,old n nt it,e.symm⟩
  by_cases l : j = x
  · subst j
    exact swap _ mz jz.symm iz ij
  by_cases r : z = x
  · subst z
    exact swap _ mj jz ij iz
  exact ⟨j,sub mj,z,sub mz,jz,old n l ij,old n r iz⟩

end Fork
end BK9.Branch
