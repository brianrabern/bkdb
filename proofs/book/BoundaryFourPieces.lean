import BoundarySourcePair

/-! # A critical graph without a separating pair needs at least four low components -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

open ThreeEdges.Cut
variable {A B C : Finset (Finset V)}

theorem Terminal.singleton_cost (t : Terminal G S A) (s : Terminal G S B) (dis : Disjoint A B)
    (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (big : (Hh).Nonempty)
    (pair : TwoPieces G S) (cover : ∀ P, Component G Ll P → P ∈ C) (one : A.card = 1) :
    4 ≤ C.card := by
  obtain ⟨D,l⟩ := card_eq_one.mp one
  have i : D ∈ A := by rw [l]; simp
  have out (x : V) (Q) (e : Passage G S D Q x) : Q ∈ C \ (A ∪ B) := by
    have n : Q ∉ A := by rw [l,mem_singleton]; exact e.ne.symm
    refine mem_sdiff.mpr ⟨cover Q e.right,fun h => ?_⟩
    have r := (t.cross m.degree tri i n e).2.2
    exact disjoint_left.mp dis i (s.closed _ ((mem_union.mp h).resolve_left n) _ ⟨x,e.rev,r⟩)
  obtain ⟨x,P,_,e⟩ := t.two_sources m tri big pair l D
  obtain ⟨y,Q,n,f⟩ := t.two_sources m tri big pair l P
  have u := card_lt_card (ssubset_iff_of_subset (singleton_subset_iff.mpr (out x P e)) |>.mpr
    ⟨Q,out y Q f,by simpa using n⟩)
  have sub : A ∪ B ⊆ C := union_subset (fun _ h => cover _ (t.members _ h))
    (fun _ h => cover _ (s.members _ h))
  have k := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint dis,one] at k
  rw [card_singleton] at u
  have := card_pos.mpr s.some
  omega

theorem four_pieces (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (big : 3 ≤ (Hh).card) (pair : TwoPieces G S)
    (cover : ∀ P, Component G Ll P → P ∈ C) : 4 ≤ C.card := by
  by_contra! low
  have pos := card_pos.mp (show 0 < (Hh).card by omega)
  have no (A B) (t : Terminal G S A) (s : Terminal G S B) (dis : Disjoint A B) : False := by
    have sub : A ∪ B ⊆ C := union_subset (fun _ h => cover _ (t.members _ h))
      (fun _ h => cover _ (s.members _ h))
    have k := card_le_card sub
    rw [card_union_of_disjoint dis] at k
    have := card_pos.mpr t.some
    have := card_pos.mpr s.some
    by_cases a : A.card = 1
    · exact (not_le_of_gt low) (t.singleton_cost s dis m tri pos pair cover a)
    exact (not_le_of_gt low) (s.singleton_cost t dis.symm m tri pos pair cover (by omega))
  have incoming (P) (p : Component G Ll P) : ∃ U, StepTo G S U P := by
    by_contra! h
    obtain ⟨A,B,t,s,l,_⟩ := Source.diverges ⟨p,h⟩ m.crit m.degree tri pos pair
    exact no A B t s l
  obtain ⟨A,t,cut⟩ := terminal_cut m big tri pair
  have sub : A ⊆ C := fun _ h => cover _ (t.members _ h)
  have lim : (C \ A).card ≤ 2 := by
    have := card_sdiff_add_card_eq_card sub
    have := card_pos.mpr t.some
    omega
  obtain ⟨x,i⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) cut.2.2.1)
  obtain ⟨_,_,_,P,k,e⟩ := mem_filter.mp i
  obtain ⟨Q,h⟩ := incoming _ e.right
  obtain ⟨y,f,r⟩ := h
  have q : Q ∉ A := fun j => k (t.closed _ j _ ⟨y,f,r⟩)
  have eq : {Q,P} = C \ A := eq_of_subset_of_card_le
    (insert_subset (mem_sdiff.mpr ⟨cover _ f.left,q⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨cover _ e.right,k⟩)))
    (by rw [card_pair f.ne]; exact lim)
  have ends (U W) (n : W ∉ A) (step : StepTo G S U W) : U ∈ ({Q,P} : Finset (Finset V)) ∧ U ≠ W := by
    obtain ⟨z,g,l⟩ := step
    rw [eq]
    exact ⟨mem_sdiff.mpr ⟨cover _ g.left,fun m => n (t.closed _ m _ ⟨z,g,l⟩)⟩,g.ne⟩
  have atQ (U) (l : StepTo G S U Q) : U = P := by
    have := ends _ _ q l
    simp only [mem_insert,mem_singleton] at this
    tauto
  have atP (U) (l : StepTo G S U P) : U = Q := by
    have := ends _ _ k l
    simp only [mem_insert,mem_singleton] at this
    tauto
  obtain ⟨U,l⟩ := incoming _ f.left
  exact no_source_pair m.crit tri pair ⟨y,f,r⟩ ((atQ U l) ▸ l) atP atQ

theorem three_piece_ore (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) (big : 3 ≤ (Hh).card) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S) (cover : ∀ P, Component G Ll P → P ∈ C) (small : C.card ≤ 3) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ConnOn G ((S.erase x).erase y) ∧
      ∃ (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V),
        OreJoin G S F A K B x y ∧ CriticalOn F A ∧ CriticalOn K (insert x B) ∧
        A.card < S.card ∧ (insert x B).card < S.card := by
  have t : ¬NoPair G S := fun h =>
    absurd ((four_pieces ⟨crit,deg,cl,h⟩ tri big pair cover).trans small) (by decide)
  unfold NoPair at t
  push Not at t
  obtain ⟨x,i,y,j,n,g⟩ := t
  exact ⟨x,i,y,j,n,g,crit.ore_split i j n g⟩

#print axioms four_pieces
#print axioms three_piece_ore
end ThreeEdges.Boundary
