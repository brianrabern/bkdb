import BoundaryMany

/-! # Low leaves that see more than one high triangle -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open Projection ThreeEdges.Cut
variable {I J W : Finset V}

/-- Three high neighbours, of which two are in different triangles. -/
def SplitLeaf (G : SimpleGraph V) [DecidableRel G.Adj] (S P : Finset V) :=
  ∃ v ∈ P, degIn G (hi G S) v = 3 ∧
    ∃ x ∈ anchors G (hi G S) v, ∃ y ∈ anchors G (hi G S) v, x ≠ y ∧ ¬G.Adj x y

def IndependentLeaf (G : SimpleGraph V) [DecidableRel G.Adj] (S P : Finset V) :=
  ∃ v ∈ P, degIn G (hi G S) v = 3 ∧
    ∀ x ∈ anchors G (hi G S) v, ∀ y ∈ anchors G (hi G S) v, ¬G.Adj x y

theorem source_double (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (pair : TwoPieces G S)
    (s : Source G S P) (i : v ∈ P) (h : x ∈ anchors G Hh v) : degIn G P x = 2 := by
  obtain ⟨U,e⟩ := pair.at_port s.1 (mem_filter.mpr ⟨(mem_anchors.mp h).1,
    degIn_pos_iff.mpr ⟨v,i,(mem_anchors.mp h).2.symm⟩⟩)
  obtain ⟨a,b,n,k,_⟩ := (e.asymmetric deg tri (fun r => s.2 U ⟨x,e.rev,r⟩)).1
  unfold degIn
  rw [k,card_pair n]

/-- Two different unordered offers suffice to leave at most one
compulsory high. A split leaf always supplies them. -/
theorem split_choices (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S) (s : Source G S P) (h : SplitLeaf G S P) :
    ∃ w, (∃ x y, Offer G S P x y) ∧
      ∀ z, w ≠ z → ∃ x y, Offer G S P x y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨v,i,l,x,j,y,k,n,g⟩ := h
  let U := anchors G Hh v
  have dbl (x) (a : x ∈ U) := source_double m.degree tri pair s i a
  have e : Offer G S P x y := ⟨n,g,dbl _ j,dbl _ k,v,i,j,k⟩
  obtain ⟨w,a,r⟩ := not_subset.mp (show ¬U ⊆ {x,y} by
    intro sub
    have b := card_le_card sub
    rw [card_pair n,show U.card = 3 from l] at b
    contradiction)
  simp only [mem_insert,mem_singleton,not_or] at r
  by_cases b : G.Adj x w
  · have no : ¬G.Adj y w := fun c => g (m.cluster x y w
      (high m (mem_anchors.mp j).1) (high m (mem_anchors.mp k).1)
      (high m (mem_anchors.mp a).1) n b c)
    have f : Offer G S P y w := ⟨Ne.symm r.2,no,dbl _ k,dbl _ a,v,i,k,a⟩
    refine ⟨y,⟨x,y,e⟩,fun z t => ?_⟩
    by_cases q : x = z
    · exact ⟨y,w,f,t,q ▸ r.1⟩
    exact ⟨x,y,e,q,t⟩
  have f : Offer G S P x w := ⟨Ne.symm r.1,b,dbl _ j,dbl _ a,v,i,j,a⟩
  refine ⟨x,⟨x,y,e⟩,fun z t => ?_⟩
  by_cases q : y = z
  · exact ⟨x,w,f,t,q ▸ r.2⟩
  exact ⟨x,y,e,t,q⟩

theorem independent_choices (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (pair : TwoPieces G S)
    (s : Source G S P) (h : IndependentLeaf G S P) (z : V) :
    ∃ x y, Offer G S P x y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨v,i,l,t⟩ := h
  let U := anchors G Hh v
  have d : 1 < (U.erase z).card := by
    rw [card_erase_eq_ite,show U.card = 3 from l]
    split <;> decide
  obtain ⟨x,a⟩ := card_pos.mp (by omega : 0 < (U.erase z).card)
  obtain ⟨y,b,n⟩ := exists_mem_ne d x
  obtain ⟨j,r⟩ := mem_erase.mp a
  obtain ⟨k,u⟩ := mem_erase.mp b
  have dbl (w) (m : w ∈ U) := source_double deg tri pair s i m
  exact ⟨x,y,⟨n.symm,t _ r _ u,dbl _ r,dbl _ u,v,i,r,u⟩,j,k⟩

/-- There may be arbitrarily many sources and terminal classes. Only
three sources need be allowed a compulsory vertex. -/
theorem split_leaves_ore [Finite V] (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) (big : 3 ≤ (Hh).card) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S)
    (sources : ∀ P, Outer G S P → Source G S P)
    (split : ∀ P, Outer G S P → SplitLeaf G S P)
    (cost : B.card ≤ 3)
    (rest : ∀ P, Outer G S P → P ∉ B → IndependentLeaf G S P) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ConnOn G ((S.erase x).erase y) ∧
      ∃ (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V),
        OreJoin G S F A K B x y ∧ CriticalOn F A ∧ CriticalOn K (insert x B) ∧
        A.card < S.card ∧ (insert x B).card < S.card := by
  by_cases sep : NoPair G S
  · have m : Core G S := ⟨crit,deg,cl,sep⟩
    obtain ⟨v,_⟩ := card_pos.mp (by omega : 0 < (Hh).card)
    let _ : Nonempty V := ⟨v⟩
    choose! w has omitOne using fun P p => split_choices m tri pair (sources P p) (split P p)
    have small : (B.image w).card ≤ 3 := card_image_le.trans cost
    exfalso
    apply many_feeders m tri big pair has small
    intro P p z n
    by_cases j : P ∈ B
    · exact omitOne P p z (fun e => n (mem_image.mpr ⟨P,j,e⟩))
    exact independent_choices deg tri pair (sources P p) (rest P p j) z
  unfold NoPair at sep
  push Not at sep
  obtain ⟨x,i,y,k,n,g⟩ := sep
  exact ⟨x,i,y,k,n,g,crit.ore_split i k n g⟩

#print axioms split_leaves_ore

end ReturnTree
end ThreeEdges.Boundary
