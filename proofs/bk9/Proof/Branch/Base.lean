import Branch.Flow

/-! Fix an optimal independent set and its active family. A group is retained only if every position can be its unique unselected vertex in this family. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

abbrev rest (E : Finset (Finset V)) (X : Finset V) := inside E (verts E \ X)

structure Base (E : Finset (Finset V)) where
  M : Hyp E
  seed : Finset V
  cl : Cl3 E seed

namespace Base
variable {D : Base E} {g e : Finset V}

def active (D : Base E) := Active E D.seed
def fixed (D : Base E) := D.active.biUnion id

structure Good (D : Base E) (X : Finset V) : Prop where
  cl : Cl3 E X
  eq : Active E X = D.active
  link : Linked E D.fixed D.seed X

theorem first (D : Base E) : D.Good D.seed := ⟨D.cl,rfl,.refl⟩

theorem Good.cand (q : D.Good X) : Cand E X := q.cl.1.1.1
theorem Good.sub (q : D.Good X) : X ⊆ verts E := q.cand.1
theorem Good.ind (q : D.Good X) : ∀ e ∈ E, ¬ e ⊆ X := q.cand.2.1
theorem Good.hole (q : D.Good X) : ∃ v, Rem (rest E X) 4 v := q.cand.2.2
theorem Good.nc (q : D.Good X) : ¬ HCol (rest E X) 4 := ncol_side D.M q.sub q.ind
theorem Good.mem (q : D.Good X) (r : Rem (rest E X) 4 v) : v ∈ verts E \ X :=
  rem_mem D.M q.sub q.ind r
theorem Good.deg (q : D.Good X) (r : Rem (rest E X) 4 v) : hdeg (rest E X) v ≤ 5 := by
  unfold rest
  have := hdeg_side_succ D.M q.ind r
  have := D.M.deg6 _ (rem_lift q.ind r)
  omega
theorem Good.sep (q : D.Good X) (r : Rail E x y) (a : x ∈ X) : y ∉ X :=
  fun b => q.ind _ r.ed.2 (insert_subset a (singleton_subset_iff.mpr b))
theorem Good.sum (q : D.Good X) (r : Rail E x y) : bit X x + bit X y ≤ 1 := by
  by_cases n : x ∈ X
  · rw [bit_in n,bit_out (q.sep r n)]
    decide
  simp [bit,n]
  split <;> decide

theorem fixed_mem (m : e ∈ D.active) (n : x ∈ e) : x ∈ D.fixed :=
  mem_biUnion.mpr ⟨e,m,n⟩

theorem Good.active (q : D.Good X) (m : e ∈ D.active) :
    e ∈ E ∧ 3 ≤ e.card ∧ (e ∩ (verts E \ X)).card = 1 := by
  rw [← q.eq] at m
  exact mem_filter.mp m

theorem Good.solo (q : D.Good X) (m : e ∈ D.active) (a : x ∈ e) (b : y ∈ e)
    (i : x ∉ X) (j : y ∉ X) : x = y := by
  obtain ⟨h,_,k⟩ := q.active m
  exact card_le_one.mp k.le _ (mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨subset_verts h a,i⟩⟩)
    _ (mem_inter.mpr ⟨b,mem_sdiff.mpr ⟨subset_verts h b,j⟩⟩)

structure Group (D : Base E) (g : Finset V) : Prop where
  mem : g ∈ D.active
  hi : ∀ i ∈ g, High E i
  disj : ∀ e ∈ D.active, ∀ i ∈ g, i ∈ e → e = g
  all : ∀ i ∈ g, ∃ X, D.Good X ∧ i ∉ X

def Pos (D : Base E) (x : V) : Prop := ∃ g, D.Group g ∧ x ∈ g

theorem Group.sz (m : D.Group g) : 3 ≤ g.card := (D.first.active m.mem).2.1
theorem Group.pos (m : D.Group g) (a : x ∈ g) : D.Pos x := ⟨g,m,a⟩
theorem Group.fix (m : D.Group g) (a : x ∈ g) : x ∈ D.fixed := fixed_mem m.mem a
theorem Group.eq (m : D.Group g) (n : D.Group e) (a : x ∈ g) (b : x ∈ e) :
    g = e := n.disj _ m.mem _ b a

theorem Group.one (m : D.Group g) (q : D.Good X) : ∃ x ∈ g, x ∉ X := by
  obtain ⟨u,l⟩ := card_pos.mp (by rw [(q.active m.mem).2.2]; decide :
    0 < (g ∩ (verts E \ X)).card)
  exact ⟨u,(mem_inter.mp l).1,(mem_sdiff.mp (mem_inter.mp l).2).2⟩

theorem Pos.fix (m : D.Pos x) : x ∈ D.fixed := by
  obtain ⟨_,h,l⟩ := m
  exact h.fix l

def Eligible (D : Base E) (X : Finset V) (x : V) : Prop :=
  x ∉ X ∧ High E x ∧ (D.Pos x ∨ ∃ t ∈ X, t ∉ D.fixed ∧ Rail E x t)

structure Binding (D : Base E) (X : Finset V) (x : V) (e : Finset V) : Prop where
  mem : e ∈ E
  here : x ∈ e
  high : High E x
  out : x ∉ X
  restX : e.erase x ⊆ X
  other : ∀ g ∈ E, x ∈ g → g ≠ e → g ⊆ verts E \ X
  trade : ∀ t ∈ e, t ≠ x → High E t ∧ Cl3 E (shift X x t) ∧
    Active E (shift X x t) = D.active

theorem Good.bind (q : D.Good X) (r : Rem (rest E X) 4 x) (d : hdeg (rest E X) x = 5) :
    ∃ e, D.Binding X x e := by
  obtain ⟨u,e,m,a,b,h⟩ := trade_edge D.M q.ind r d
  refine ⟨e,m,a,⟨rem_lift q.ind r,u⟩,(mem_sdiff.mp (q.mem r)).2,b,h,?_⟩
  intro t n ne
  obtain ⟨v,k⟩ := trade_cl3 D.M q.cl r d m a b h n ne
  exact ⟨(trade_cl2 D.M q.cl.1 r d b h n ne).1,v,k.trans q.eq⟩

end Base
end BK9.Branch
