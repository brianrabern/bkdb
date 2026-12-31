import BoundaryDirection

/-! # A terminal class of components -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

open ThreeEdges.Cut
variable {A : Finset (Finset V)}

structure Terminal (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (A : Finset (Finset V)) : Prop where
  some : A.Nonempty
  members : ∀ D ∈ A, Component G (lo G S) D
  closed : ∀ D ∈ A, ∀ P, StepTo G S D P → P ∈ A
  paths : ∀ D ∈ A, ∀ P ∈ A, CanReach G S D P

theorem terminal_class (d : Component G Ll D) :
    ∃ A, Terminal G S A ∧ ∀ P ∈ A, CanReach G S D P := by
  let all := (lo G S).powerset.filter (Component G (lo G S))
  let cone (P) := all.filter (CanReach G S P)
  have own (U) (u : Component G Ll U) : U ∈ cone U :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr u.sub,u⟩,.refl⟩
  have sub (U W) (i : W ∈ cone U) : cone W ⊆ cone U := by
    intro B j
    obtain ⟨k,l⟩ := mem_filter.mp j
    exact mem_filter.mpr ⟨k,((mem_filter.mp i).2.trans l)⟩
  obtain ⟨U,i,h⟩ := exists_min_image (cone D) (fun U => (cone U).card) ⟨D,own _ d⟩
  have u := (mem_filter.mp (mem_filter.mp i).1).2
  refine ⟨cone U,⟨⟨_,own _ u⟩,fun _ j => (mem_filter.mp (mem_filter.mp j).1).2,
    ?_,?_⟩,fun _ j => (mem_filter.mp (sub _ _ i j)).2⟩
  · rintro B j W ⟨v,e,b⟩
    exact mem_filter.mpr ⟨(mem_filter.mp (own _ e.right)).1,
      ((mem_filter.mp j).2.tail ⟨v,e,b⟩)⟩
  intro B j W l
  have eq : cone B = cone U := eq_of_subset_of_card_le (sub _ _ j) (h B (sub _ _ i j))
  exact (mem_filter.mp (show W ∈ cone B by rw [eq]; exact l)).2

theorem TwoPieces.at_port (pair : TwoPieces G S) (d : Component G Ll D)
    (i : x ∈ ports G Hh D) : ∃ P, Passage G S D P x := by
  obtain ⟨j,k⟩ := mem_filter.mp i
  obtain ⟨r,u,a⟩ := degIn_pos_iff.mp k
  obtain ⟨B,C,b,c,n,l,m,f⟩ := pair x j
  have e : Passage G S B C x :=
    ⟨b,c,n,mem_filter.mpr ⟨j,l⟩,mem_filter.mpr ⟨j,m⟩,f⟩
  rcases f r (d.sub u) a with t|t
  · exact ⟨C,(d.unique b u t).symm ▸ e⟩
  exact ⟨B,(d.unique c u t).symm ▸ e.rev⟩

theorem Passage.both (e : Passage G S D P x) (crit : CriticalOn G S)
    (deg : ∀ v ∈ S, degIn G S v ≤ 5) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (l : CanReach G S D P) (r : CanReach G S P D) : Link G S D P x := by
  have two := fun v i => (tri v i).le
  have first : Responsive G D x := by
    by_contra n
    exact n (e.reverse_response crit two (e.asymmetric deg tri n).2.2 r)
  exact ⟨e.left,e.right,e.ne,e.port,e.other,e.cover,first,
    e.rev.reverse_response crit two first l⟩

theorem Terminal.cross (t : Terminal G S A) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (i : D ∈ A) (j : P ∉ A)
    (e : Passage G S D P x) :
    OddBridge G P x ∧ degIn G D x = 1 ∧ Responsive G D x :=
  e.rev.asymmetric deg tri fun h => j (t.closed D i P ⟨x,e,h⟩)

theorem Terminal.internal (t : Terminal G S A) (m : Core G S)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (i : D ∈ A) (j : P ∈ A)
    (e : Passage G S D P x) : x ∈ endsIn G S A D :=
  mem_filter.mpr ⟨(mem_filter.mp e.port).1,P,j,
    e.both m.crit m.degree tri (t.paths _ i _ j) (t.paths _ j _ i)⟩

theorem Terminal.next (t : Terminal G S A) (m : Core G S)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (i : D ∈ A) (j : P ∈ A) (n : D ≠ P) :
    ∃ U ∈ A, ∃ x, Link G S D U x := by
  have h (W) (p : CanReach G S D W) : D = W ∨ ∃ U ∈ A, ∃ x, Link G S D U x := by
    induction p with
    | refl => exact .inl rfl
    | @tail B C _ step ih =>
      rcases ih with rfl|u
      · obtain ⟨v,e,a⟩ := step
        have g := t.closed _ i _ ⟨v,e,a⟩
        exact .inr ⟨_,g,v,e.both m.crit m.degree tri (t.paths _ i _ g) (t.paths _ g _ i)⟩
      exact .inr u
  exact (h _ (t.paths _ i _ j)).resolve_left n

end ThreeEdges.Boundary
