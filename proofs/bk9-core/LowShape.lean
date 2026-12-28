import LowBoundary

/-! The two exits with a common color need at least eight boundary edges. -/
namespace Reopen.Door.Clear.LowEdge
open Finset SimpleGraph BK9 BK9.GallaiForest
open scoped Classical
variable {W : Type} [DecidableEq W] {L : SimpleGraph W} [DecidableRel L.Adj]
  {D U T : Finset W} {x y z : W}

variable [Fintype W]

omit [DecidableRel L.Adj] [DecidableEq W] in
theorem connectedPiece (L : SimpleGraph W) (x : W) : ConnOn L (piece L x) := by
  apply connOn_of_root (inside.mpr (Reachable.rfl (G := L) (u := x)))
  intro y m
  rw [inside,reachable_iff_reflTransGen] at m
  induction m with
  | refl => exact .refl
  | tail p e ih => exact ih.tail ⟨e,inside.mpr ((reachable_iff_reflTransGen ..).mpr (p.tail e))⟩

omit [DecidableEq W] in
theorem localDegree (m : y ∈ piece L x) : degIn L (piece L x) y = L.degree y := by
  have eq : anchors L (piece L x) y = L.neighborFinset y := by
    ext w; rw [mem_anchors,mem_neighborFinset]
    exact ⟨And.right,fun e => ⟨inside.mpr ((inside.mp m).trans e.reachable),e⟩⟩
  rw [degIn,eq,card_neighborFinset_eq_degree]

omit [DecidableEq W] in
theorem pieceCost (L : SimpleGraph W) [DecidableRel L.Adj] (x : W) :
    cost L (piece L x) = ∑ v ∈ piece L x, weight L v :=
  sum_congr rfl fun _ m => by rw [localDegree m]; rfl

theorem Bridge.leaf {w a b} (P : Bridge L (piece L w) U T a b)
    (M : SimpleEnd L U) (N : SimpleEnd L T) (mx : x ∈ U) (my : y ∈ T)
    (ne : x ≠ a) :
    Leaf L x y := by
  have big : #U = 4 :=
    M.2.resolve_left fun one => ne (card_le_one.mp one.le x mx a P.left)
  have rest := card_erase_add_one (mem_erase.mpr ⟨ne,mx⟩ : x ∈ U.erase a)
  rw [card_erase_of_mem P.left,big] at rest
  obtain ⟨i,j,d,h⟩ := card_eq_two.mp (show #((U.erase a).erase x) = 2 by omega)
  have read (v) (m : v ∈ ({i,j} : Finset W)) :
      x ≠ v ∧ v ≠ a ∧ v ∈ U ∧ L.degree v ≤ 3 := by
    rw [← h] at m
    obtain ⟨e,z⟩ := mem_erase.mp m
    obtain ⟨n,u⟩ := mem_erase.mp z
    have k := P.deg u
    rw [localDegree (P.sub.1 u),ite_eq_right n] at k
    have := M.1.degIn_add_one u
    exact ⟨e.symm,n,u,by omega⟩
  obtain ⟨xi,ia,mi,li⟩ := read i (by simp)
  obtain ⟨xj,ja,mj,lj⟩ := read j (by simp)
  have out : y ∉ U := fun k => disjoint_left.mp P.dis k my
  refine ⟨i,j,a,li,lj,M.1 _ mx _ mi xi,M.1 _ mx _ mj xj,M.1 _ mx _ P.left ne,
    M.1 _ mi _ mj d,M.1 _ mi _ P.left ia,M.1 _ mj _ P.left ja,
    fun e => out (e.symm ▸ P.left),fun e => out (e.symm ▸ mi),fun e => out (e.symm ▸ mj),?_⟩
  by_cases yb : y = b
  · exact .inl (yb.symm ▸ P.adj.symm)
  have size : #T = 4 :=
    N.2.resolve_left fun one => yb (card_le_one.mp one.le y my b P.right)
  have k := P.rev.deg P.right
  rw [localDegree (P.rev.sub.1 P.right),ite_eq_left rfl] at k
  have l := P.rev.deg my
  rw [localDegree (P.rev.sub.1 my),ite_eq_right yb] at l
  have := N.1.degIn_add_one my
  have := N.1.degIn_add_one P.right
  exact .inr ⟨b,N.1 _ my _ P.right yb,P.adj.symm,by omega,by omega⟩

theorem Bridge.alternative {w a b} (P : Bridge L (piece L w) U T a b)
    (M : SimpleEnd L U) (N : SimpleEnd L T) (mx : x ∈ U) (my : y ∈ T)
    (off : ¬L.Adj x y) :
    Leaf L x y ∨ Leaf L y x := by
  by_cases e : x = a
  · have ne : y ≠ b := by rintro rfl; subst x; exact off P.adj
    exact .inr (P.rev.leaf N M my mx ne)
  exact .inl (P.leaf M N mx my e)

theorem shape (g : GallaiOn L univ) (cap : ∀ v, L.degree v ≤ 4)
    (cl : ∀ S, CliqueOn L S → #S ≤ 4) : Shape L := by
  have K (v) : Tree L (piece L v) :=
    ⟨⟨v,inside.mpr .rfl⟩,connectedPiece L v,g.mono (subset_univ _),
      fun x m => by rw [localDegree m]; exact cap x,fun S _ => cl S⟩
  refine ⟨fun x => by rw [← pieceCost]; exact (K x).lower.1,?_⟩
  intro x y path ne off small
  rw [← pieceCost] at small
  have mx : x ∈ piece L x := inside.mpr .rfl
  have my := inside.mpr path
  obtain ⟨U,T,a,b,P,M,N⟩ := (K x).bridge small (fun h => off (h _ mx _ my ne))
  rw [← P.join] at mx my
  rcases mem_union.mp mx with l|l <;> rcases mem_union.mp my with r|r
  · exact (off (M.1 _ l _ r ne)).elim
  · exact P.alternative M N l r off
  · exact P.rev.alternative N M l r off
  exact (off (N.1 _ l _ r ne)).elim

end Reopen.Door.Clear.LowEdge
