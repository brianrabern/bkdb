import BK9.Partition
import BK9.Witnesses

/-! # A degree-six reduction by minimizing the number of highs

Start with a bipartite set R and unrestricted complement J. Every degree-four
vertex in J can be exchanged with either neighbour in R. The only new
degree-four vertices are the entering vertex and some of its neighbours.
-/
open Finset
open BK9.K6Free (e2 e2_insert e2_erase degIn_insert_self degIn_insert_of_notMem
  colOn_of_degIn_lt colOn_union_add)
namespace BK9.Six
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R : Finset V} {x y z : V}

def cost (G : SimpleGraph V) [DecidableRel G.Adj] (J R : Finset V) : ℤ :=
  (e2 G J : ℤ) + (e2 G R : ℤ) - 2 * (J.card : ℤ)

-- Cost identity adapted from proofs/k6-free-additions/Cross.lean.
theorem cost_swap {A : Finset V} {v u : V} (hv : v ∈ A) (hu : u ∈ R) (hvR : v ∉ R) (huA : u ∉ A) :
    cost G (insert u (A.erase v)) (insert v (R.erase u))
        + 2 * (degIn G A v : ℤ) + 2 * (degIn G R u : ℤ) + (if G.Adj u v then 4 else 0)
      = cost G A R + 2 * (degIn G A u : ℤ) + 2 * (degIn G R v : ℤ) := by
  have huA' : u ∉ A.erase v := fun h => huA (mem_erase.mp h).2
  have hvR' : v ∉ R.erase u := fun h => hvR (mem_erase.mp h).2
  have a1 := e2_insert (G := G) huA'
  have a2 := e2_erase (G := G) hv
  have a3 : degIn G (insert v (A.erase v)) u
      = degIn G (A.erase v) u + if G.Adj u v then 1 else 0 :=
    degIn_insert_of_notMem (notMem_erase v A)
  rw [insert_erase hv] at a3
  have r1 := e2_insert (G := G) hvR'
  have r2 := e2_erase (G := G) hu
  have r3 : degIn G (insert u (R.erase u)) v
      = degIn G (R.erase u) v + if G.Adj v u then 1 else 0 :=
    degIn_insert_of_notMem (notMem_erase u R)
  rw [insert_erase hu] at r3
  have c0 : 0 < A.card := card_pos.mpr ⟨v, hv⟩
  have c1 : (insert u (A.erase v)).card = A.card := by
    rw [card_insert_of_notMem huA', card_erase_of_mem hv]
    omega
  unfold cost
  by_cases hadj : G.Adj u v
  · have hadj' : G.Adj v u := hadj.symm
    simp only [hadj, ↓reduceIte] at a3 ⊢
    simp only [hadj', ↓reduceIte] at r3
    omega
  · have hadj' : ¬ G.Adj v u := fun h => hadj h.symm
    simp only [hadj, ↓reduceIte] at a3 ⊢
    simp only [hadj', ↓reduceIte] at r3
    omega

variable [Fintype V]

def Split (G : SimpleGraph V) (J R : Finset V) : Prop :=
  Disjoint J R ∧ J ∪ R = univ ∧ ColOn G R 2

def Opt (G : SimpleGraph V) [DecidableRel G.Adj] (J R : Finset V) : Prop :=
  Split G J R ∧ ∀ A B, Split G A B → cost G J R ≤ cost G A B

def High (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (x : V) : Prop :=
  x ∈ J ∧ degIn G J x = 4

def highs (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) :=
  J.filter fun x => degIn G J x = 4

omit [Fintype V] [DecidableEq V] in
theorem mem_highs : x ∈ highs G J ↔ High G J x := mem_filter

def Best (G : SimpleGraph V) [DecidableRel G.Adj] (J R : Finset V) : Prop :=
  Opt G J R ∧ ∀ A B, Opt G A B → (highs G J).card ≤ (highs G A).card

theorem exists_best (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ J R, Best G J R := by
  classical
  have s : Split G univ ∅ :=
    ⟨by simp,by simp,fun _ => 0,by simp,by simp⟩
  obtain ⟨⟨J,R⟩,a,b⟩ := exists_min_image
    (univ.filter fun p : Finset V × Finset V => Split G p.1 p.2)
    (fun p => cost G p.1 p.2) ⟨(univ,∅),mem_filter.mpr ⟨mem_univ _,s⟩⟩
  have o : Opt G J R :=
    ⟨(mem_filter.mp a).2,fun X Y h => b (X,Y) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  obtain ⟨⟨A,B⟩,h,k⟩ := exists_min_image
    (univ.filter fun p : Finset V × Finset V => Opt G p.1 p.2)
    (fun p => (highs G p.1).card) ⟨(J,R),mem_filter.mpr ⟨mem_univ _,o⟩⟩
  exact ⟨A,B,(mem_filter.mp h).2,fun X Y i => k (X,Y) (mem_filter.mpr ⟨mem_univ _,i⟩)⟩

variable (d : ∀ v, G.degree v ≤ 6)
include d

theorem bound (o : Opt G J R) (v : V) : degIn G J v + degIn G R v ≤ 6 := by
  rw [← degIn_union o.1.1]
  exact (degIn_le_degree _ _).trans (d v)

omit d in
theorem cross (o : Opt G J R) (hx : x ∈ J) (l : degIn G R x ≤ 1) :
    degIn G J x ≤ 2 := by
  have n := disjoint_left.mp o.1.1 hx
  have s : Split G (J.erase x) (insert x R) := by
    refine ⟨disjoint_left.mpr ?_,?_,?_⟩
    · intro i hi j
      exact disjoint_left.mp o.1.1 (mem_erase.mp hi).2
        ((mem_insert.mp j).resolve_left (mem_erase.mp hi).1)
    · rw [← o.1.2.1]
      ext
      simp only [mem_union,mem_erase,mem_insert]
      grind
    refine colOn_of_degIn_lt (v := x) ?_ ?_
    · rw [erase_insert n]; exact o.1.2.2
    rw [degIn_insert_self]
    omega
  have k := o.2 _ _ s
  have a := e2_erase (G := G) hx
  have b := e2_insert (G := G) n
  have c := card_pos.mpr (show J.Nonempty from ⟨x,hx⟩)
  unfold cost at k
  rw [card_erase_of_mem hx] at k
  omega

theorem max_four (o : Opt G J R) (hx : x ∈ J) : degIn G J x ≤ 4 := by
  have k := bound d o x
  by_cases l : degIn G R x ≤ 1
  · exact (cross o hx l).trans (by decide)
  omega

theorem two (o : Opt G J R) (hx : High G J x) : degIn G R x = 2 := by
  have k := bound d o x
  have m := hx.2
  by_cases l : degIn G R x ≤ 1
  · have := cross o hx.1 l
    omega
  omega

theorem exchange_data (o : Opt G J R) (hx : High G J x) (hy : y ∈ R) (a : G.Adj x y) :
    Opt G (insert y (J.erase x)) (insert x (R.erase y)) ∧
      degIn G R y = 1 ∧ High G (insert y (J.erase x)) y := by
  have n := disjoint_left.mp o.1.1 hx.1
  have m := disjoint_right.mp o.1.1 hy
  have e := two d o hx
  have s : Split G (insert y (J.erase x)) (insert x (R.erase y)) := by
    have f := hx.1
    refine ⟨disjoint_left.mpr ?_,?_,?_⟩
    · intro i hi j
      rcases mem_insert.mp hi with rfl|k
      · exact (mem_erase.mp ((mem_insert.mp j).resolve_left a.ne.symm)).1 rfl
      exact disjoint_left.mp o.1.1 (mem_erase.mp k).2
        (mem_erase.mp ((mem_insert.mp j).resolve_left (mem_erase.mp k).1)).2
    · rw [← o.1.2.1]
      ext
      simp only [mem_union,mem_erase,mem_insert]
      grind
    refine colOn_of_degIn_lt (v := x) ?_ ?_
    · rw [erase_insert (fun h => n (mem_erase.mp h).2)]
      exact o.1.2.2.mono (erase_subset _ _)
    rw [degIn_insert_self]
    have := GallaiForest.degIn_erase_lt hy a
    omega
  have r : 1 ≤ degIn G R y := by
    by_contra! l
    have c : ColOn G (insert x R) 2 := by
      have z : ColOn G (insert x (R.erase y) ∪ {y}) 2 := by
        refine K6Free.colOn_union_of_degIn_lt s.2.2 _ fun v hv => ?_
        obtain rfl := mem_singleton.mp hv
        have i : anchors G (insert x (R.erase v) ∪ {v}) v ⊆ {x} := by
          intro u hu
          obtain ⟨b,g⟩ := mem_anchors.mp hu
          rcases mem_union.mp b with b'|b'
          · rcases mem_insert.mp b' with rfl|j
            · simp
            have p : 0 < degIn G R v := card_pos.mpr ⟨u,mem_anchors.mpr ⟨(mem_erase.mp j).2,g⟩⟩
            omega
          exact (g.ne.symm (mem_singleton.mp b')).elim
        exact lt_of_le_of_lt (card_le_card i) (by simp)
      apply z.mono
      intro i h
      simp only [mem_union,mem_insert,mem_singleton,mem_erase] at h ⊢
      grind
    have t : Split G (J.erase x) (insert x R) := by
      refine ⟨disjoint_left.mpr ?_,?_,c⟩
      · intro i hi j
        exact disjoint_left.mp o.1.1 (mem_erase.mp hi).2
          ((mem_insert.mp j).resolve_left (mem_erase.mp hi).1)
      rw [← o.1.2.1]
      have := hx.1
      ext
      simp only [mem_union,mem_erase,mem_insert]
      grind
    have k := o.2 _ _ t
    have b := e2_erase (G := G) hx.1
    have u := e2_insert (G := G) n
    have v := card_pos.mpr (show J.Nonempty from ⟨x,hx.1⟩)
    have f := hx.2
    unfold cost at k
    rw [card_erase_of_mem hx.1] at k
    omega
  have b := cost_swap (G := G) hx.1 hy n m
  simp only [a.symm, ↓reduceIte] at b
  have u := bound d o y
  have f := hx.2
  have l := o.2 _ _ s
  have j := degIn_insert_of_notMem (G := G) (x := y) (notMem_erase x J)
  rw [insert_erase hx.1] at j
  simp only [a.symm, ↓reduceIte] at j
  refine ⟨⟨s,fun A B h => le_trans (by omega) (o.2 A B h)⟩,by omega,mem_insert_self _ _,?_⟩
  rw [degIn_insert_self]
  omega

theorem exchange (o : Opt G J R) (hx : High G J x) (hy : y ∈ R) (a : G.Adj x y) :
    Opt G (insert y (J.erase x)) (insert x (R.erase y)) :=
  (exchange_data d o hx hy a).1

variable (free : G.CliqueFree 3)
include free

omit d [Fintype V] [DecidableRel G.Adj] in
theorem no_common (a : G.Adj x y) (b : G.Adj z x) : ¬ G.Adj z y := by
  intro c
  apply free {x,y,z}
  refine ⟨?_,by simp [a.ne,b.ne.symm,c.ne.symm]⟩
  intro i hi j hj ne
  simp only [mem_coe,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | assumption | exact a.symm | exact b.symm | exact c.symm

/-- An old high adjacent to the departing vertex cannot stay high.
Any newly high vertex other than the entrant sees the entrant. -/
theorem change (o : Opt G J R) (hx : High G J x) (hy : y ∈ R) (a : G.Adj x y)
    (hz : High G (insert y (J.erase x)) z) (n : z ≠ y) :
    z ≠ x ∧ ¬ G.Adj z x ∧ (G.Adj z y ∨ High G J z) := by
  obtain ⟨k,b⟩ := mem_erase.mp ((mem_insert.mp hz.1).resolve_left n)
  have u := hz.2
  have m : y ∉ J.erase x := fun i => disjoint_left.mp o.1.1 (mem_erase.mp i).2 hy
  rw [degIn_insert_of_notMem m] at u
  have l := max_four d o b
  have v := degIn_mono (G := G) (erase_subset x J) z
  have f : ¬ G.Adj z x := by
    intro e
    have j := no_common free a e
    have r := GallaiForest.degIn_erase_lt hx.1 e
    simp only [j, ↓reduceIte] at u
    omega
  refine ⟨k,f,?_⟩
  by_cases e : G.Adj z y
  · exact Or.inl e
  simp only [e, ↓reduceIte] at u
  exact Or.inr ⟨b,by omega⟩

/-- The high degree of the entering vertex is at least the high
degree of the departing one. All its high neighbours are new. -/
theorem expansion (best : Best G J R) (hx : High G J x) (hy : y ∈ R) (a : G.Adj x y) :
    let A := insert y (J.erase x)
    degIn G (highs G J) x ≤ degIn G (highs G A) y ∧
    Disjoint (anchors G (highs G A) y) (highs G J) := by
  let A := insert y (J.erase x)
  let D := insert x (anchors G (highs G J) x)
  have sub : D ⊆ highs G J := by
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact mem_highs.mpr hx
    exact (mem_anchors.mp h).1
  have inc : highs G A ⊆ insert y (anchors G (highs G A) y ∪ (highs G J \ D)) := by
    intro i hi
    by_cases n : i = y
    · exact mem_insert.mpr (.inl n)
    obtain ⟨ne,no,e⟩ := change d free best.1 hx hy a (mem_highs.mp hi) n
    apply mem_insert_of_mem
    rcases e with iy|old
    · exact mem_union_left _ (mem_anchors.mpr ⟨hi,iy.symm⟩)
    refine mem_union_right _ (mem_sdiff.mpr ⟨mem_highs.mpr old,fun j => ?_⟩)
    exact no (mem_anchors.mp ((mem_insert.mp j).resolve_left ne)).2.symm
  have b := best.2 _ _ (exchange d best.1 hx hy a)
  change (highs G J).card ≤ (highs G A).card at b
  have l := (card_le_card inc).trans (card_insert_le _ _)
  have k := card_union_le (anchors G (highs G A) y) (highs G J \ D)
  have r := card_sdiff_of_subset sub
  have q := card_le_card sub
  have c : D.card = (anchors G (highs G J) x).card + 1 :=
    card_insert_of_notMem (fun h => (mem_anchors.mp h).2.ne rfl)
  change degIn G (highs G J) x ≤ degIn G (highs G A) y ∧ _
  refine ⟨by unfold degIn; omega,disjoint_left.mpr ?_⟩
  intro i hi old
  obtain ⟨m,e⟩ := mem_anchors.mp hi
  have f := (mem_highs.mp m).2
  have g := (mem_highs.mp old).2
  have v := (change d free best.1 hx hy a (mem_highs.mp m) e.ne.symm).2.1
  have s := degIn_insert_of_notMem (G := G) (x := i) (notMem_erase x J)
  rw [insert_erase hx.1] at s
  have u : y ∉ J.erase x := fun h => disjoint_left.mp best.1.1.1 (mem_erase.mp h).2 hy
  rw [degIn_insert_of_notMem u] at f
  simp only [v,e.symm, ↓reduceIte] at s f
  omega

end BK9.Six
