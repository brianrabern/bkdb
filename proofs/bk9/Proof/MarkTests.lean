import PlainTest

/-! # Recording the relevant tests before choosing the reservations -/

namespace BK9.V3.Slots.Displays
open Finset SimpleGraph HighLabels
open scoped Classical
variable {V N A : Type*} [DecidableEq V] {G J K : SimpleGraph V}
    {F : Restriction A N V} {S R T : Finset V} {P : Finset (Finset V)}
    {t : V → Finset V} {m : V → V} {s : A} {n : N} {x y h j : V}
    (D : Displays G F)

/-- Inclusion of the two existential tests on this particular witness.
The empty test will be derived, using the ambient degree bound. -/
structure Recorded (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V)
    (P : Finset (Finset V)) (m : V → V) (K : SimpleGraph V) [DecidableRel K.Adj]
    (R : Finset V) : Prop where
  plain : ∀ {T h j x n}, LowTriangle K R T h j → T ∩ protectedSet J S P = {x} →
    J.Adj (m x) h → h ∈ F.family.pool n → D.plain n h
  strong : ∀ {T h j x}, LowTriangle K R T h j → x ∈ T ∩ protectedSet J S P →
    J.Adj x j → D.strength (m x)

namespace WitnessPlacement
variable {D} [DecidableRel J.Adj] [DecidableRel K.Adj]
    (q : D.WitnessPlacement s J S P) (p : ProtectedReduction J S P t m K R)
    (d : LowTriangle K R T h j) (hn : h ∈ F.family.pool n)
include q p d hn

theorem mark_node (xt : x ∈ T ∩ protectedSet J S P) (e : J.Adj (m x) h) :
    F.family.high s n (m x) ∧ D.red (m x) := by
  have mark := (mem_inter.mp xt).2
  have mx : OffHigh J S P (m x) := (p.label _ mark).2
  obtain ⟨k,hk⟩ := q.moving mx
  have eq := q.same mx (p.sub d.hx) e hk.2 hn
  subst k
  obtain ⟨Q,hQ,xQ⟩ := (mem_protected.mp mark).2
  exact ⟨hk,x,⟨s,q.terminal (p.family.terminal x mark).swap⟩,fun _ => q.fixed hQ xQ⟩

variable [Fintype V] [Fintype N] [DecidableEq N]
    {blocked : N → Finset V}
    (sol : Matching.Solution F.family D.matching blocked s)
    (seen : D.Recorded J S P m K R)
include sol seen

theorem no_single (eq : T ∩ protectedSet J S P = {x}) (e : J.Adj (m x) h) : False := by
  obtain ⟨ha,red⟩ := q.mark_node p d hn (x := x) (by rw [eq]; simp) e
  have two := (q.positions.single_pool p d eq e hn).1
  obtain ⟨_,high⟩ := q.moving (p.off (p.tips d).1)
  exact sol.no_single n two (mem_filter.mpr ⟨hn,seen.plain d eq e hn⟩)
    (mem_filter.mpr ⟨ha.2,red⟩) ⟨high.1,hn⟩ ha

theorem no_double [DecidableRel G.Adj] (inc : J ≤ G) (bound : ∀ v, G.degree v ≤ 9)
    (clique : ∀ n, (F.site n).seven = true → CliqueOn G (F.site n).carrier)
    (eq : T ∩ protectedSet J S P = {x,y}) (xy : x ≠ y)
    (ex : J.Adj (m x) h) (ey : J.Adj (m y) h)
    (free : ¬ triangular G (anchors J S h \ (T ∩ protectedSet J S P).image m)) : False := by
  have xt : x ∈ T ∩ protectedSet J S P := by rw [eq]; simp
  have yt : y ∈ T ∩ protectedSet J S P := by rw [eq]; simp
  obtain ⟨ha,red⟩ := q.mark_node p d hn xt ex
  obtain ⟨hb,red'⟩ := q.mark_node p d hn yt ey
  have strength {u} (ut : u ∈ T ∩ protectedSet J S P) : D.strength (m u) := by
    obtain ⟨v,w⟩ := mem_inter.mp ut
    rcases p.split_tips q.lone d w v with a | a
    · exact seen.strong d ut a.1
    · exact seen.strong d.swap ut a.1
  have ne : m x ≠ m y := fun e => xy
    (p.family.mates_injective (mem_inter.mp xt).2 (mem_inter.mp yt).2 e)
  have oh := p.off (p.tips d).1
  obtain ⟨_,high⟩ := q.moving oh
  have hh : F.family.high s n h := ⟨high.1,hn⟩
  have three : F.family.occupancy n = 3 := by
    have sub : ({m x,m y,h} : Finset V) ⊆ F.family.occupied s n :=
      insert_subset (F.family.high_mem _ _ _ ha) (insert_subset (F.family.high_mem _ _ _ hb)
        (singleton_subset_iff.mpr (F.family.high_mem _ _ _ hh)))
    have le := card_le_card sub
    rw [card_eq_three.mpr ⟨_,_,_,ne,ex.ne,ey.ne,rfl⟩,F.family.size] at le
    have := F.pool_sizes n
    omega
  have sub : (T ∩ protectedSet J S P).image m ⊆ (F.site n).carrier := by
    rw [eq,image_insert,image_singleton]
    exact insert_subset (in_carrier ha.2) (singleton_subset_iff.mpr (in_carrier hb.2))
  have empty := q.empty_of_contacts inc bound clique oh hn three sub free
  exact sol.no_double n three empty
    (mem_filter.mpr ⟨ha.2,red,strength xt⟩)
    (mem_filter.mpr ⟨hb.2,red',strength yt⟩) ne hh ha hb

end WitnessPlacement
end BK9.V3.Slots.Displays
