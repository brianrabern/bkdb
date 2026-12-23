import Six.Exchange
import Six.Layers
import Six.Kempe
import Six.Separation
import Six.Example19
import Six.ThreeCycles
import Six.Consecutive
import Six.Example150

/-! # Two disjoint sets of promotions in the degree-six problem

See Six.Frame, Six.Density, Six.Track, Six.Joint, Six.Drop, Six.Compare, Six.Layers,
Six.Fork, Six.Kempe, Six.Separation, Six.Example19, Six.Last, Six.TwinPaths,
Six.ThreeCycles, Six.Packing and Six.Consecutive for the structural and numerical consequences.
These are necessary conditions on a counterexample. The remaining
three-colouring problem is open in this development.
-/
open Finset
open BK9.K6Free (degIn_insert_of_notMem colOn_union_add)
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R : Finset V} {x y z : V}

def promoted (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (x y : V) :=
  anchors G (highs G (insert y (J.erase x))) y

variable (d : ∀ v, G.degree v ≤ 6) (free : G.CliqueFree 3)
include d free

/-- A promotion uses an old degree-three vertex with three neighbours in R. -/
theorem profile (o : Opt G J R) (hx : High G J x) (hy : y ∈ R) (a : G.Adj x y)
    (hz : z ∈ promoted G J x y) :
    z ∈ J ∧ ¬ G.Adj z x ∧ degIn G J z = 3 ∧ degIn G R z = 3 := by
  obtain ⟨m,e⟩ := mem_anchors.mp hz
  have h := mem_highs.mp m
  obtain ⟨_,b,_⟩ := change d free o hx hy a h e.ne.symm
  have j := (mem_erase.mp ((mem_insert.mp h.1).resolve_left e.ne.symm)).2
  have n := disjoint_left.mp o.1.1 hx.1
  have r := two d (exchange d o hx hy a) h
  have k := h.2
  have u : y ∉ J.erase x := fun i => disjoint_left.mp o.1.1 (mem_erase.mp i).2 hy
  rw [degIn_insert_of_notMem u] at k
  rw [degIn_insert_of_notMem (fun i => n (mem_erase.mp i).2)] at r
  have q := degIn_insert_of_notMem (G := G) (x := z) (notMem_erase x J)
  have s := degIn_insert_of_notMem (G := G) (x := z) (notMem_erase y R)
  rw [insert_erase hx.1] at q
  rw [insert_erase hy] at s
  simp only [e.symm,b, ↓reduceIte] at q s k r
  exact ⟨j,b,by omega,by omega⟩

/-- A promotion at y cannot be adjacent to the other choice p. Otherwise
p would have degree both one and two in the new bipartite set. -/
theorem exclusive (o : Opt G J R) (hx : High G J x) (hy : y ∈ R) (a : G.Adj x y)
    {p : V} (hp : p ∈ R) (b : G.Adj x p) (n : p ≠ y) (hz : z ∈ promoted G J x y) :
    ¬ G.Adj z p := by
  intro e
  have h := mem_highs.mp (mem_anchors.mp hz).1
  have i : p ∈ insert x (R.erase y) := mem_insert_of_mem (mem_erase.mpr ⟨n,hp⟩)
  have u := (exchange_data d (exchange d o hx hy a) h i e).2.1
  have l := (exchange_data d o hx hp b).2.1
  have m := disjoint_left.mp o.1.1 hx.1
  have k := degIn_insert_of_notMem (G := G) (x := p) (notMem_erase y R)
  rw [insert_erase hy] at k
  rw [degIn_insert_of_notMem (fun j => m (mem_erase.mp j).2)] at u
  have r := no_common free a b.symm
  simp only [b.symm,r, ↓reduceIte] at k u
  omega

/-- In a minimum state a high with k high neighbours forces at least
2k distinct degree-three vertices outside its closed neighbourhood. -/
theorem twice (best : Best G J R) (hx : High G J x) :
    2 * degIn G (highs G J) x ≤
      (J.filter fun z => ¬ G.Adj z x ∧ degIn G J z = 3 ∧ degIn G R z = 3).card := by
  obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp (show 1 < (anchors G R x).card from
    (show 1 < degIn G R x by rw [two d best.1 hx]; decide))
  obtain ⟨i,e⟩ := mem_anchors.mp ha
  obtain ⟨j,f⟩ := mem_anchors.mp hb
  have l : degIn G (highs G J) x ≤ (promoted G J x a).card :=
    (expansion d free best hx i e).1
  have k : degIn G (highs G J) x ≤ (promoted G J x b).card :=
    (expansion d free best hx j f).1
  have dis : Disjoint (promoted G J x a) (promoted G J x b) :=
    disjoint_left.mpr fun _ u v => exclusive d free best.1 hx i e j f n.symm u
      (mem_anchors.mp v).2.symm
  have sub : promoted G J x a ∪ promoted G J x b ⊆
      J.filter fun z => ¬ G.Adj z x ∧ degIn G J z = 3 ∧ degIn G R z = 3 := by
    intro z hz
    rcases mem_union.mp hz with u|v
    · exact mem_filter.mpr (profile d free best.1 hx i e u)
    exact mem_filter.mpr (profile d free best.1 hx j f v)
  have q := card_le_card sub
  rw [card_union_of_disjoint dis] at q
  omega

/-- Any counterexample has a bipartite side and a non-three-colourable
side with maximum degree four satisfying the promotion bound. -/
theorem reduction (bad : ¬ G.Colorable 5) :
    ∃ J R, Best G J R ∧ ColOn G R 2 ∧ ¬ ColOn G J 3 ∧
      (∀ x ∈ J, degIn G J x ≤ 4) ∧
      ∀ x, High G J x → 2 * degIn G (highs G J) x ≤
        (J.filter fun z => ¬ G.Adj z x ∧ degIn G J z = 3 ∧ degIn G R z = 3).card := by
  obtain ⟨A,B,b⟩ := exists_best G
  refine ⟨A,B,b,b.1.1.2.2,?_,fun _ h => max_four d b.1 h,fun _ h => twice d free b h⟩
  intro c
  apply bad
  rw [← colOn_univ_iff,← b.1.1.2.1]
  exact colOn_union_add c b.1.1.2.2

end BK9.Six
