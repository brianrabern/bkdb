import Branch.Meet

/-! Type I triangles cannot support a charge. The two exchanges would give a common ordinary neighbour of the high triangle. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

namespace Plan
variable {p : D.Plan}


theorem Hit.edge (h : p.Hit X x y A B) : ({x,y} : Finset V) ∈ rest E X :=
  mem_inside.mpr ⟨h.rail.ed.2,pair_sub (h.good.mem h.sp.rem)
    (mem_sdiff.mpr ⟨subset_verts h.rail.ed.2 (by simp),h.right.1⟩)⟩

theorem Hit.tip (h : p.Hit X x y A B) :
    ∃ w ∈ A, w ≠ y ∧ ({x,w} : Finset V) ∈ rest E X := by
  obtain ⟨w,wy,wx,m,r,_⟩ := partner h.good.four h.opt h.deg
    (self_mem_smark h.good.four h.opt) h.edge (mem_insert_of_mem h.mem)
  exact ⟨w,(mem_insert.mp (smark_subset m)).resolve_left wx,wy,r⟩

theorem Hit.contact (h : p.Hit X x y A B) (v : t ∈ X) (r : Rail E x t) (s : Rail E y t)
    (wA : w ∈ A) (wy : w ≠ y) (xw : ({x,w} : Finset V) ∈ rest E X) :
    OAdj E t w ∧ ∀ z, ({y,z} : Finset V) ∈ inside (rest E X) A → OAdj E t z → z = y ∨ z = w := by
  obtain ⟨C,F,q,eq,_,_,cont,u,k⟩ := h.ordinary v r
  obtain ⟨z,m,n,e⟩ := h.rev.tip
  have zA := (mem_insert.mp (mem_erase.mp m).2).resolve_left n
  have yz : ({y,z} : Finset V) ∈ inside (rest E (shift X x t)) C := by
    rw [eq]
    exact mem_inside.mpr ⟨e,pair_sub h.mem zA⟩
  have yc := (mem_inside.mp yz).2 (by simp : y ∈ _)
  have forced (U W) (l : D.Tight (shift X x t) t U W)
      (d : D.billed (shift X x t) U W ⊆ D.billed X A B) : y ∈ U := by
    obtain ⟨a,o,i,_,_⟩ := cont U W l d
    have xa : x ≠ a := by
      intro h
      subst a
      obtain ⟨g,mg,xg⟩ := mem_verts.mp (mem_erase.mp (l.sp.2.1 ▸ mem_union_left W o)).2
      exact (mem_sdiff.mp ((mem_inside.mp mg).2 xg)).2 (mem_shift.mpr (Or.inl rfl))
    exact (Rail.eq D.M.chain r.rev s.rev i h.rail.ne xa) ▸ o
  have l := q.choose.resolve_right (fun j => disjoint_left.mp q.sp.2.2.1 yc (forced _ _ j k))
  have yn : y ∉ shift X x t := by simp [mem_shift,h.rail.ne.symm,h.right.1]
  have yt := l.close s.rev.ed yn yc
  obtain ⟨wc,tw⟩ := meet h.good.four l.good.four h.opt l.opt h.deg l.deg eq
    h.mark yt h.rail.ne.symm s.ne wA xw
  have te : OAdj E t w := ⟨ne_of_pair_mem l.good.four.wf tw,(mem_inside.mp tw).1⟩
  refine ⟨te,?_⟩
  intro i yi ti
  have ic : i ∈ C := by
    rw [← eq] at yi
    exact (mem_inside.mp yi).2 (by simp)
  have add (a) (ac : a ∈ C) (ta : OAdj E t a) :
      ({t,a} : Finset V) ∈ inside (rest E (shift X x t)) (insert t C) := by
    obtain ⟨g,mg,ag⟩ := mem_verts.mp (mem_erase.mp (q.sp.2.1 ▸ mem_union_left F ac)).2
    exact mem_inside.mpr ⟨mem_inside.mpr ⟨ta.2,pair_sub (q.good.mem q.sp.rem)
      ((mem_inside.mp mg).2 ag)⟩,pair_sub (mem_insert_self ..) (mem_insert_of_mem ac)⟩
  rcases three_edges l.deg.le (add _ ic ti) (add _ yc s.rev.ed) (add _ wc te)
      (by simp) (by simp) (by simp) with a|a|a
  · exact Or.inl (b2_pair_inj ti.1.symm a)
  · exact Or.inr (b2_pair_inj ti.1.symm a)
  exact False.elim (wy (b2_pair_inj s.ne a).symm)

theorem Hit.triangle (h : p.Hit X x y A B) (v : t ∈ X) (r : Rail E x t) (s : Rail E y t) :
    False := by
  obtain ⟨w,wa,wy,xw⟩ := h.tip
  obtain ⟨z,m,zx,yz⟩ := h.rev.tip
  have za := (mem_insert.mp (mem_erase.mp m).2).resolve_left zx
  have zy := (mem_erase.mp m).1
  obtain ⟨tw,all⟩ := h.contact v r s wa wy xw
  have tz := (h.rev.contact v s r m zx yz).1
  have := (all z (mem_inside.mpr ⟨yz,pair_sub h.mem za⟩) tz).resolve_left zy
  subst z
  exact D.M.chain.fan r.left s.left r.right h.rail.ed r.ed s.ed
    (OAdj.symm ⟨ne_of_pair_mem h.good.four.wf xw,(mem_inside.mp xw).1⟩)
    (OAdj.symm ⟨ne_of_pair_mem h.good.four.wf yz,(mem_inside.mp yz).1⟩) tw.symm

end Plan
end Base
end BK9.Branch
