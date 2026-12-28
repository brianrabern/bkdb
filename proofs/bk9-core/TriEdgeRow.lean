import TriEncode

/-! A blocked edge has equal singleton lists. The local table uses
only this condition and tightness at the two ends. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

open Masks

def lowPair (G : SimpleGraph V) (U : Finset V) :=
  ∃ x y, G.Adj x y ∧ U = {x,y}

omit [Fintype V] in
theorem pairDeg (e : G.Adj x y) (z : V) :
    degIn G {x,y} z = (decide (G.Adj x z)).toNat + (decide (G.Adj y z)).toNat := by
  rw [degIn,anchors,card_filter,sum_pair e.ne]
  by_cases u : G.Adj z x <;> by_cases v : G.Adj z y <;> simp [G.adj_comm (v := z),u,v]

omit [Fintype V] [DecidableRel G.Adj] in
theorem pairConn (e : G.Adj x y) : TwoConnOn G {x,y} := by
  have con (D : Finset V) (sub : D ⊆ {x,y}) : ConnOn G D := by
    intro u i v j
    by_cases n : u = v
    · subst v; exact .refl
    have r := sub i
    have t := sub j
    refine .tail .refl ⟨?_,j⟩
    simp only [mem_insert,mem_singleton] at r t
    have := e.symm
    grind
  exact ⟨con _ (Subset.refl _),fun _ _ => con _ (erase_subset ..)⟩

theorem tightPair (cap : Cap G) (m : {x,y} ∈ pieces G) (e : G.Adj x y)
    (bad : ¬ListCol G {x,y} (lists G f)) :
    ∃ i, i < 4 ∧ ∀ z ∈ ({x,y} : Finset V), lists G f z = {i} ∧
      Set.InjOn f ↑(anchors G (highs G) z) ∧ degIn G (highs G) z = 3 := by
  obtain ⟨S,h⟩ := lists_equal (pairConn e) (insert_nonempty ..)
    (fun _ i => (available (f := f) cap m i).1) bad
  have one : #S = 1 := by
    rw [← (h x (by simp)).2,pairDeg e]
    simp [e.symm]
  obtain ⟨i,rfl⟩ := card_eq_one.mp one
  have hi : i ∈ lists G f x := by rw [(h x (by simp)).1]; simp
  refine ⟨i,mem_range.mp (mem_sdiff.mp hi).1,fun z l => ?_⟩
  obtain ⟨a,b⟩ := h z l
  refine ⟨a,(available cap m l).2 (by rw [a,b]),?_⟩
  have lo : 4 - #((anchors G (highs G) z).image f) ≤ 1 := by
    have k := le_card_sdiff ((anchors G (highs G) z).image f) (range 4)
    rw [card_range,← lists,a,card_singleton] at k
    exact k
  have t := card_image_le (s := anchors G (highs G) z) (f := f)
  change _ ≤ degIn G (highs G) z at t
  have := (splitDegree m l).1
  have := cap z
  have n : G.degree z ≠ 5 := fun h => pieceLow m l (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [card_singleton] at b
  omega

def mass3 (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (a b c : V) :=
  degIn G U a + 8 * degIn G U b + 64 * degIn G U c

variable (M : Board G Q a b c f)
include M

theorem Board.record (cap : Cap G) (free : G.CliqueFree 5) (m : U ∈ pieces G)
    (edge : lowPair G U) (hit : Q ∈ near G U) :
    ∃ l r, Ticket l r ∧ load3 l + load3 r = mass3 G U a b c ∧
      ∀ p ∈ turns, barred l r p = false → ListCol G U (lists G (turn4 Q a b f p)) := by
  obtain ⟨x,y,e,rfl⟩ := edge
  let t := line4 G Q a b c f
  have eq : load3 (t x) + load3 (t y) = mass3 G {x,y} a b c := by
    simp only [t,line4,load3,mass3,pairDeg e]
    omega
  have max (z) : degIn G {x,y} z ≤ 2 := by
    rw [pairDeg e]; cases decide (G.Adj x z) <;> cases decide (G.Adj y z) <;> decide
  have both (z) (d : degIn G {x,y} z = 2) : G.Adj x z ∧ G.Adj y z := by
    rw [pairDeg e] at d
    by_cases l : G.Adj x z <;> by_cases r : G.Adj y z <;> simp_all
  refine ⟨t x,t y,⟨maskSmall _,maskSmall _,?_,?_⟩,eq,?_⟩
  · rw [eq,mass3]
    obtain ⟨z,i,w,j,k⟩ := (mem_filter.mp hit).2.2
    have u := degIn_pos_iff.mpr ⟨z,i,k.symm⟩
    rw [M.eq,mem_insert,mem_insert,mem_singleton] at j
    rcases j with rfl|rfl|rfl <;> omega
  · rw [eq,mass3]
    by_contra! n
    have h (z) (i : z ∈ Q) : G.Adj x z ∧ G.Adj y z := by
      apply both
      have := max a
      have := max b
      have := max c
      rw [M.eq,mem_insert,mem_insert,mem_singleton] at i
      rcases i with rfl|rfl|rfl <;> omega
    have off (z) (l : z ∈ ({x,y} : Finset V)) : z ∉ Q :=
      fun j => pieceLow m l (highSub M.tri j)
    apply free (insert x (insert y Q))
    constructor
    · rw [coe_insert,coe_insert]
      apply (M.tri.clique.insert (a := y) (fun z i _ => (h z i).2)).insert
      intro z i _
      rcases Set.mem_insert_iff.mp i with rfl|l
      · exact e
      exact (h z l).1
    rw [card_insert_of_notMem (by simp [e.ne,off x (by simp)]),
      card_insert_of_notMem (off y (by simp)),M.tri.size]
  intro p l ok
  by_contra bad
  have s := turnShape _ l
  let g := turn4 Q a b f p
  obtain ⟨i,k,z⟩ := tightPair cap m e bad
  have code (w) (u : w ∈ ({x,y} : Finset V)) :
      row (t w) p = mask4 (range 4 \ {i}) := by
    have sub : (anchors G (highs G) w).image g ⊆ range 4 := image_subset_iff.mpr
      fun v j => mem_range.mpr ((M.paint s).1 _ (mem_anchors.mp j).1)
    rw [show t w = line4 G Q a b c f w from rfl,M.encode s w (z _ u).2.1,
      ← (z w u).1,lists,Finset.sdiff_sdiff_eq_self sub]
  rw [barred,code x (by simp),code y (by simp)] at ok
  interval_cases i <;> contradiction

end Reopen.Door.Clear.Tri.Signed
