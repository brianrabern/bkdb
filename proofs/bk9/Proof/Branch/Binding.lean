import Branch.Base

/-! A binding is either an ordinary edge outside the active family or a whole group. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

namespace Binding

theorem inside (b : D.Binding X x e) (m : t ∈ e) (n : t ≠ x) : t ∈ X :=
  b.restX (mem_erase.mpr ⟨n,m⟩)

theorem meets (b : D.Binding X x e) (q : D.Good X) (l : g ∈ D.active)
    (v : t ∈ e) (w : t ∈ g) : g = e := by
  obtain ⟨hg,sz,k⟩ := q.active l
  have gx : x ∈ g := by
    by_cases h : t = x
    · exact h ▸ w
    by_contra n
    obtain ⟨r,p⟩ := card_pos.mp (by rw [k]; decide : 0 < (g ∩ (verts E \ X)).card)
    obtain ⟨rg,rX⟩ := mem_inter.mp p
    have rx : r ≠ x := fun z => n (z ▸ rg)
    have rt : r ≠ t := fun z => (mem_sdiff.mp rX).2 (z ▸ b.inside v h)
    have d := (b.trade _ v h).2.2
    rw [← d] at l
    have a := (mem_filter.mp l).2.2
    apply rt
    refine card_le_one.mp a.le r (mem_inter.mpr ⟨rg,mem_sdiff.mpr
      ⟨(mem_sdiff.mp rX).1,by simp [mem_shift,rx,(mem_sdiff.mp rX).2]⟩⟩)
      t (mem_inter.mpr ⟨w,mem_sdiff.mpr ⟨subset_verts hg w,by simp [mem_shift,h]⟩⟩)
  by_contra ne
  have a := b.other _ hg gx ne
  rw [inter_eq_left.mpr a] at k
  omega

theorem next (b : D.Binding X x e) (q : D.Good X) (v : t ∈ e) (n : t ≠ x) :
    D.Good (shift X x t) ∧ (D.Group e ∨ (e = {x,t} ∧ x ∉ D.fixed ∧ t ∉ D.fixed ∧ Rail E x t)) := by
  obtain ⟨th,cl,act⟩ := b.trade _ v n
  by_cases sz : 3 ≤ e.card
  · have l : e ∈ D.active := by
      rw [← q.eq]
      refine mem_filter.mpr ⟨b.mem,sz,?_⟩
      rw [inter_eq_singleton b.here (mem_sdiff.mpr ⟨subset_verts b.mem b.here,b.out⟩) b.restX,
        card_singleton]
    have go (i) (m : i ∈ e) (ne : i ≠ x) : D.Good (shift X x i) :=
      ⟨(b.trade _ m ne).2.1,(b.trade _ m ne).2.2,
        q.link.trans (.group (fixed_mem l b.here) (fixed_mem l m))⟩
    refine ⟨go _ v n,Or.inl ⟨l,?_,fun z h _ a c => b.meets q h a c,?_⟩⟩
    · intro i m
      by_cases ne : i = x
      · exact ne ▸ b.high
      exact (b.trade _ m ne).1
    · intro i m
      by_cases ne : i = x
      · subst i
        exact ⟨X,q,b.out⟩
      exact ⟨_,go _ m ne,by simp [mem_shift,ne]⟩
  have out (i) (m : i ∈ e) : i ∉ D.fixed := by
    intro h
    obtain ⟨g,k,a⟩ := mem_biUnion.mp h
    have eq := b.meets q k m a
    exact sz (eq ▸ (q.active k).2.1)
  have r : Rail E x t := by
    have eq := eq_of_subset_of_card_le (insert_subset b.here (singleton_subset_iff.mpr v))
      (by rw [card_pair n.symm]; omega)
    exact ⟨b.high,th,n.symm,eq.symm ▸ b.mem⟩
  have eq := eq_of_subset_of_card_le (insert_subset b.here (singleton_subset_iff.mpr v))
    (by rw [card_pair n.symm]; omega)
  have i := out _ b.here
  have j := out _ v
  exact ⟨⟨cl,act,q.link.trans ⟨_,shifted D.M.chain r i j b.out (b.inside v n)⟩⟩,
    Or.inr ⟨eq.symm,i,j,r⟩⟩

theorem eligible (b : D.Binding X x e) (q : D.Good X) : D.Eligible X x := by
  obtain ⟨m,n⟩ := pick_spec (D.M.wf _ b.mem) b.here
  refine ⟨b.out,b.high,?_⟩
  rcases (b.next q m n).2 with h|⟨_,_,a,r⟩
  · exact Or.inl (h.pos b.here)
  exact Or.inr ⟨_,b.inside m n,a,r⟩

theorem at_group (b : D.Binding X x e) (q : D.Good X) (m : D.Group g) (i : x ∈ g) : g = e :=
  b.meets q m.mem b.here i

theorem at_rail (b : D.Binding X x e) (q : D.Good X)
    (r : Rail E x t) (m : t ∈ X) :
    e = {x,t} ∧ x ∉ D.fixed ∧ t ∉ D.fixed ∧ D.Good (shift X x t) := by
  have eq : e = {x,t} := by
    by_contra ne
    exact (mem_sdiff.mp (b.other _ r.ed.2 (by simp) (Ne.symm ne) (by simp : t ∈ _))).2 m
  have tm : t ∈ e := by rw [eq]; simp
  obtain ⟨s,h⟩ := b.next q tm r.ne.symm
  rcases h with l|⟨_,i,j,_⟩
  · have k := l.sz
    rw [eq,card_pair r.ne] at k
    contradiction
  exact ⟨eq,i,j,s⟩

end Binding

theorem Good.eligible (q : D.Good X) (r : Rem (rest E X) 4 x) (d : hdeg (rest E X) x = 5) :
    D.Eligible X x := by
  obtain ⟨_,b⟩ := q.bind r d
  exact b.eligible q

end Base
end BK9.Branch
