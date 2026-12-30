import BoundaryExtend
import AgreeRows
import CriticalSplit

/-! # When the boundary equations force an Ore separation -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c : V → Colour}

open ThreeEdges.Cut
variable [Fintype V]
local notation "Hi" => hi G S
local notation "Lo" => lo G S

/-- Local degeneracy is necessary in the very same component where
the simultaneous extension runs short. -/
theorem collision (m : Core G S) (big : 3 ≤ (Hi).card)
    (tri : ∀ v ∈ Hi, degIn G Hi v = 2) :
    ∃ D, Component G Lo D ∧ (signals G Hi D).card ≤ 3 ∧
      (∃ x ∈ ports G Hi D, x ∉ single G Hi D ∧
        ((∀ w, Balanced G w D → weight G D w x = 0) ∨
         ∃ y ∈ ports G Hi D, G.Adj x y ∧
           ∀ w, Balanced G w D → weight G D w x = weight G D w y)) := by
  have three (v) (i : v ∈ Hi) : degIn G Lo v ≤ 3 := by
    have k := part (G := G) (S := S) v
    rw [tri v i,(high m i).2] at k
    omega
  have ex : ∃ d : Row G Lo, ¬Enough G Hi d.val := by
    by_contra! all
    apply m.crit.bad
    exact signal_colour (L := Lo) Subset.rfl (fun v i => (tri v i).le)
      (fun x i y j z k => m.cluster x y z (high m i) (high m j) (high m k))
      (fun x i => (cost x).trans (three x i)) all
  obtain ⟨⟨U,d⟩,fail⟩ := ex
  change ¬Enough G Hi U at fail
  have few : (signals G Hi U).card ≤ 3 := by
    by_contra! n
    exact fail ⟨by omega,fun k => by omega⟩
  have miss : ∃ x ∈ ports G Hi U, ¬Detect G Hi U x := by
    by_contra! all
    have eq : signals G Hi U = ports G Hi U := filter_true_of_mem all
    apply fail
    unfold Enough
    rw [eq]
    refine ⟨Slots.many_ports m big d,fun k => ?_⟩
    by_contra! once
    have n := cut_once m.crit low_sub (card_pos.mp (by omega : 0 < (Hi).card)) d once
    exact (show ¬(4 ≤ (3 : ℕ)) by decide) (n.trans k.le)
  obtain ⟨x,i,n⟩ := miss
  have a : ¬Seen G Hi U x := fun h => n ⟨i,.inr h⟩
  refine ⟨U,d,few,x,i,fun h => n ⟨i,.inl h⟩,?_⟩
  unfold Seen at a
  by_cases h : ∃ w, Balanced G w U ∧ weight G U w x ≠ 0
  · have r := not_and.mp a h
    push Not at r
    obtain ⟨y,e,⟨j,b,g⟩,u,l⟩ := r
    exact .inr ⟨y,mem_filter.mpr ⟨u,degIn_pos_iff.mpr ⟨j,b,g.symm⟩⟩,e,l⟩
  push Not at h
  exact .inl h

/-- Local nonvanishing and separation within each clique suffice. There
is no independence assumption between different components. -/
theorem ore_separation (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) (big : 3 ≤ (Hi).card) (tri : ∀ v ∈ Hi, degIn G Hi v = 2)
    (visible : ∀ D, Component G Lo D → ∀ x ∈ ports G Hi D, Detect G Hi D x) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ConnOn G ((S.erase x).erase y) ∧
      ∃ (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V),
        OreJoin G S F A K B x y ∧ CriticalOn F A ∧ CriticalOn K (insert x B) ∧
        A.card < S.card ∧ (insert x B).card < S.card := by
  by_cases p : NoPair G S
  · obtain ⟨U,d,_,x,i,n,k⟩ := collision ⟨crit,deg,cl,p⟩ big tri
    have s := (visible U d x i).2.resolve_left n
    rcases k with h|⟨y,j,e,h⟩
    · obtain ⟨w,b,u⟩ := s.1
      exact (u (h _ b)).elim
    obtain ⟨m,r⟩ := mem_filter.mp j
    obtain ⟨v,t,g⟩ := degIn_pos_iff.mp r
    obtain ⟨w,b,u⟩ := s.2 y e ⟨v,t,g.symm⟩ m
    exact (u (h _ b)).elim
  unfold NoPair at p
  push Not at p
  obtain ⟨x,hx,y,hy,n,e⟩ := p
  exact ⟨x,hx,y,hy,n,e,crit.ore_split hx hy n e⟩

#print axioms collision
#print axioms ore_separation
end ThreeEdges.Boundary
