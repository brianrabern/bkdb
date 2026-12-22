import AllTerminals
import MarkContacts

/-! # Edges among marks in a clique

Choose the original tip used by each ordered pair of marks. If two
incidences use the same tip, high transitivity and the unique lift of
the opposite edge force the other two equalities of the triangle.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj]
    {S R Z : Finset V} {t : V → Finset V} {m : V → V}
    {x y z w a b c : V}

namespace MarkReduction
variable (p : MarkReduction G S Z t m K R)
include p

theorem tip_high (hx : x ∈ Z) (rep : markRep Z m x a) : HighAt G S a := by
  classical
  obtain ⟨ha,hb⟩ := (p.family.terminal _ hx).tip_high p.original p.bound
  rcases rep with rfl | ⟨_,rfl⟩
  · exact ha
  · exact hb

theorem lift_ends (cl : CliqueOn K R) :
    ∃ g : V → V → V, (∀ x ∈ Z, ∀ y, markRep Z m x (g x y)) ∧
      ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → G.Adj (g x y) (g y x) := by
  classical
  have pick (x y : V) : ∃ a, markRep Z m x a ∧
      (x ∈ Z → y ∈ Z → x ≠ y → ∃ b, markRep Z m y b ∧ G.Adj a b) := by
    by_cases use : x ∈ Z ∧ y ∈ Z ∧ x ≠ y
    · obtain ⟨hx,hy,ne⟩ := use
      obtain ⟨a,b,xa,yb,e⟩ := (p.lifts.edge _ (p.marks hx) _ (p.marks hy)).mp
        (cl _ (p.marks hx) _ (p.marks hy) ne)
      exact ⟨a,xa,fun _ _ _ => ⟨b,yb,e⟩⟩
    · exact ⟨x,.inl rfl,fun hx hy ne => (use ⟨hx,hy,ne⟩).elim⟩
  choose g data using pick
  refine ⟨g,fun x _ y => (data x y).1,?_⟩
  intro x hx y hy ne
  obtain ⟨a,ya,e⟩ := (data x y).2 hx hy ne
  obtain ⟨b,xb,f⟩ := (data y x).2 hy hx ne.symm
  have eq := (p.lifts.unique _ (p.marks hx) _ (p.marks hy) _ _ _ _
    (data x y).1 ya e xb (data y x).1 f.symm).2
  exact eq ▸ e

variable (cluster : HighClusters G S) {g : V → V → V}
    (rep : ∀ x ∈ Z, ∀ y, markRep Z m x (g x y))
    (adj : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → G.Adj (g x y) (g y x))
include rep adj

include cluster in
theorem same_tip (hx : x ∈ Z) (hy : y ∈ Z) (hz : z ∈ Z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (same : g x y = g x z) :
    g y x = g y z ∧ g z x = g z y := by
  have diff : g y x ≠ g z x := fun eq =>
    yz (p.family.mark_unique (p.family.stays hy) (p.family.stays hz) (rep _ hy x)
      (eq.symm ▸ rep _ hz x))
  have edge : G.Adj (g y x) (g z x) := cluster _ _ _ (p.tip_high hy (rep _ hy x))
    (p.tip_high hz (rep _ hz x)) (p.tip_high hx (rep _ hx y)) diff
    (adj _ hy _ hx xy.symm) (same.symm ▸ adj _ hz _ hx xz.symm)
  exact p.lifts.unique _ (p.marks hy) _ (p.marks hz) _ _ _ _
    (rep _ hy x) (rep _ hz x) edge (rep _ hy z) (rep _ hz y) (adj _ hy _ hz yz)

theorem not_three (hx : x ∈ Z) (hy : y ∈ Z) (hz : z ∈ Z) (hw : w ∈ Z)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (same : g x y = g x z) (also : g x y = g x w) : False := by
  have touch {u} (hu : u ∈ Z) (ne : x ≠ u) (eq : g x y = g x u) :
      u ∈ tipContacts G Z m R (g x y) := by
    rw [eq]
    exact mem_tipContacts.mpr ⟨p.marks hu,_,rep _ hu x,adj _ hx _ hu ne⟩
  have sub : ({y,z,w} : Finset V) ⊆ tipContacts G Z m R (g x y) :=
    insert_subset (touch hy xy rfl) (insert_subset (touch hz xz same)
      (singleton_subset_iff.mpr (touch hw xw also)))
  have le := (card_le_card sub).trans (p.two_upper hx (rep _ hx y))
  rw [card_eq_three.mpr ⟨y,z,w,yz,yw,zw,rfl⟩] at le
  omega

omit p adj [DecidableRel G.Adj] [DecidableRel K.Adj] [DecidableEq V] in
theorem pigeon (hx : x ∈ Z) (y z w : V) :
    g x y = g x z ∨ g x y = g x w ∨ g x z = g x w := by
  have cases (u) : g x u = x ∨ g x u = m x := (rep x hx u).imp_right And.right
  rcases cases y with a | a <;> rcases cases z with b | b <;>
    rcases cases w with c | c <;> first
      | exact .inl (a.trans b.symm)
      | exact .inr (.inl (a.trans c.symm))
      | exact .inr (.inr (b.trans c.symm))

include cluster in
theorem no_four_at_tip (hx : x ∈ Z) (hy : y ∈ Z) (hz : z ∈ Z) (hw : w ∈ Z)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (same : g x y = g x z) : False := by
  obtain ⟨sy,sz⟩ := p.same_tip cluster rep adj hx hy hz xy xz yz same
  rcases pigeon rep hw x y z with a | a | a
  · have xeq := (p.same_tip cluster rep adj hw hx hy xw.symm yw.symm xy a).1
    exact p.not_three rep adj hx hy hz hw xy xz xw yz yw zw same xeq.symm
  · have xeq := (p.same_tip cluster rep adj hw hx hz xw.symm zw.symm xz a).1
    exact p.not_three rep adj hx hy hz hw xy xz xw yz yw zw same (same.trans xeq.symm)
  · have yeq := (p.same_tip cluster rep adj hw hy hz yw.symm zw.symm yz a).1
    exact p.not_three rep adj hy hx hz hw xy.symm yz yw xz xw zw sy (sy.trans yeq.symm)

omit rep adj in
include cluster in
theorem three_marks (cl : CliqueOn K R) : Z.card ≤ 3 := by
  obtain ⟨g,f,e⟩ := p.lift_ends cl
  by_contra! large
  obtain ⟨Q,sub,size⟩ := exists_subset_card_eq (show 4 ≤ Z.card by omega)
  obtain ⟨i,j,k,l,ij,ik,il,jk,jl,kl,rfl⟩ := card_eq_four.mp size
  have hi : i ∈ Z := sub (by simp)
  have hj : j ∈ Z := sub (by simp)
  have hk : k ∈ Z := sub (by simp)
  have hl : l ∈ Z := sub (by simp)
  rcases pigeon f hi j k l with a | a | a
  · exact p.no_four_at_tip cluster f e hi hj hk hl ij ik il jk jl kl a
  · exact p.no_four_at_tip cluster f e hi hj hl hk ij il ik jl jk kl.symm a
  · exact p.no_four_at_tip cluster f e hi hk hl hj ik il ij kl jk.symm jl.symm a

end MarkReduction
end BK9.V3
