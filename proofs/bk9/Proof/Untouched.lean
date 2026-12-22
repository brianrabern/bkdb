import MarkTests

/-! # The same solution excludes all marked terminal triangles, XV §§2–4 -/

namespace BK9.V3.Slots.Displays.WitnessPlacement
open Finset SimpleGraph HighLabels BK9.V3.Partition
open scoped Classical
variable {V N A : Type*} [DecidableEq V] [Fintype V] [DecidableEq N] [Fintype N]
    {G J K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel K.Adj]
    {F : Restriction A N V} {D : Displays G F} {S R B T : Finset V}
    {P : Finset (Finset V)} {t : V → Finset V} {m : V → V} {s : A} {blocked : N → Finset V}
    (q : D.WitnessPlacement s J S P) (p : ProtectedReduction J S P t m K R)
    (sol : Matching.Solution F.family D.matching blocked s)
    (seen : D.Recorded J S P m K R) (w : Witness G (F.H s) J S)
    (minimum : Primary G (F.H s) B) (bound : ∀ v, G.degree v ≤ 9)
    (clique : ∀ n, (F.site n).seven = true → CliqueOn G (F.site n).carrier)
include q p sol seen w minimum bound clique

theorem untouched {x y} (d : LowTriangle K R T x y) :
    Disjoint T (protectedSet J S P) := by
  apply Finset.disjoint_left.mpr
  intro z zt zm
  have ne : (T ∩ protectedSet J S P).Nonempty := ⟨z,mem_inter.mpr ⟨zt,zm⟩⟩
  obtain ⟨a,b,ord,all,size,_,_,_,free⟩ := w.reserve_rows minimum bound p q.lone d ne
  have oriented : LowTriangle K R T a b := by
    rcases ord with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d
    · exact d.swap
  obtain ⟨n,_,hn⟩ := q.moving (p.off (p.tips oriented).1)
  rcases size with one | two
  · obtain ⟨u,eq⟩ := card_eq_one.mp one
    exact q.no_single p oriented hn sol seen eq (all u (by rw [eq]; simp))
  · obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp two
    exact q.no_double p oriented hn sol seen w.edges bound clique eq uv
      (all u (by rw [eq]; simp)) (all v (by rw [eq]; simp)) free

/-- The five or the nine in the actual reduced graph. The same minimum
and same blocked sets are used for every terminal in every witness. -/
theorem small_orders : R.card = 5 ∨ R.card = 9 :=
  q.small_of_untouched p sol (fun d => q.untouched p sol seen w minimum bound clique d)

end BK9.V3.Slots.Displays.WitnessPlacement
