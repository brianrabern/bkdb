import Branch.Closing

/-! The five-colour theorem of nested-013 for finite edge families without multiplicities. The ordinary graph case supplies exactly the input to reverse-006. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}


theorem Base.Good.no_minus {D : Base E} (q : D.Good X) (nk : ¬ HasK6 E) (ih : Ind E)
    (c : K5Minus (rest E X) a b t x y) : False := by
  obtain ⟨ra,rb,rt,rx,dx,ry,dy,ne,ab,at',bt,ax,bx,tx,ay,by',ty⟩ := c
  have edge (i j : V) (m : ({i,j} : Finset V) ∈ rest E X) : OAdj E i j :=
    ⟨ne_of_pair_mem q.four.wf m,(mem_inside.mp m).1⟩
  have l := edge _ _ ab
  have r := edge _ _ at'
  have s := edge _ _ bt
  apply Fork.impossible (E := E) (x := x) (y := y) (T := {a,b,t})
  refine ⟨D.M,nk,ih,card_eq_three.mpr ⟨a,b,t,l.1,r.1,s.1,rfl⟩,?_,?_,
    (q.eligible rx dx).2.1,(q.eligible ry dy).2.1,?_,?_,ne⟩
  · intro i m j n d
    simp only [mem_insert,mem_singleton] at m n
    rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl
    · exact False.elim (d rfl)
    · exact l.2
    · exact r.2
    · exact l.symm.2
    · exact False.elim (d rfl)
    · exact s.2
    · exact r.symm.2
    · exact s.symm.2
    exact False.elim (d rfl)
  · intro i m
    apply rem_lift q.ind
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact ra.1
    · exact rb.1
    exact rt.1
  · intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact edge _ _ ax
    · exact edge _ _ bx
    exact edge _ _ tx
  · intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact edge _ _ ay
    · exact edge _ _ by'
    exact edge _ _ ty

theorem step [Fintype V] (h : Hyp E) (ih : Ind E) : HasK6 E := by
  by_contra nk
  obtain ⟨X₀,h₀⟩ := exists_cl3 h
  let D : Base E := ⟨h,X₀,h₀⟩
  obtain ⟨p⟩ := D.plan
  obtain ⟨X,x,A,B,b⟩ := p.best
  have w := walk b.good.four (p.guide X) b b.opt b.deg
  rcases k5minus_of_retInput b.good.four w with ⟨Q,s,c,r⟩|⟨_,_,_,_,_,k⟩
  · exact no_five h nk ih s (fun u m v n l => (mem_inside.mp (c u m v n l)).1)
      (fun _ i => rem_lift b.good.ind (r _ i))
  exact b.good.no_minus nk ih k

theorem five : Five := by
  intro V _ _ E
  induction E using (measure fun I : Finset (Finset V) => (verts I).card).wf.induction with
  | h E ih =>
    intro h
    exact step h (fun F lt => ih F lt)

end BK9.Branch
