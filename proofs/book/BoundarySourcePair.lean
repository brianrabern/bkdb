import BoundaryDivergence

/-! # Two components cannot form a source class together -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

theorem end_passage (pair : TwoPieces G S) (d : Component G Ll D)
    (h : x ∈ responsiveEnds G Hh D) : ∃ P, Passage G S D P x := by
  obtain ⟨i,w,b,n⟩ := mem_ends.mp h
  apply pair.at_port d
  refine mem_filter.mpr ⟨i.1,?_⟩
  by_contra! no
  exact n (sum_eq_zero fun v j => ite_eq_right fun e =>
    Nat.not_lt_of_ge no (degIn_pos_iff.mpr ⟨v,j,e.symm⟩))

theorem no_source_pair (crit : CriticalOn G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S) (l : StepTo G S P D) (r : StepTo G S D P)
    (left : ∀ U, StepTo G S U D → U = P) (right : ∀ U, StepTo G S U P → U = D) : False := by
  obtain ⟨x,e,a⟩ := l
  obtain ⟨y,f,b⟩ := r
  have two := fun v i => (tri v i).le
  let W := S \ (D ∪ P)
  have sub (U B) (d : Component G Ll U)
      (all : ∀ A, StepTo G S A U → A = B) (h : U ∪ B = D ∪ P) :
      responsiveEnds G Hh U ⊆ responsiveEnds G W U := by
    intro v j
    obtain ⟨A,k⟩ := end_passage pair d j
    have t := (mem_ends.mp j).2
    have eq := all _ ⟨v,k.rev,t⟩
    subst A
    have g : W = (S \ U) \ B := by rw [sdiff_sdiff,h]
    exact mem_ends.mpr ⟨g.symm ▸ k.free two,t⟩
  have s := sub D P f.left left rfl
  have t := sub P D e.left right (union_comm ..)
  have base : Base G S D := ⟨crit,f.left.sub,f.left.nonempty,two⟩
  have j := (mem_filter.mp e.port).1
  have i := (mem_filter.mp f.port).1
  have u : x ∈ responsiveEnds G Hh D := mem_ends.mpr ⟨⟨j,two _ j⟩,a⟩
  have v : y ∈ responsiveEnds G Hh P := mem_ends.mpr ⟨⟨i,two _ i⟩,b⟩
  rcases (component_cover crit f.left f.right f.ne).dichotomy with z|z|⟨eq,small,_⟩
  · exact notMem_empty x (z ▸ s u)
  · exact notMem_empty y (z ▸ t v)
  have ub : x ∈ responsiveEnds G Hh P := mem_ends.mpr ⟨⟨j,two _ j⟩,
    (mem_ends.mp (eq ▸ s u : x ∈ responsiveEnds G W P)).2⟩
  obtain ⟨c,p⟩ := base.start
  have Hc : FourOn G Hh c := ⟨fun _ l => p.bound _ (base.outside l),
    fun _ l _ k => p.valid _ (base.outside l) _ (base.outside k)⟩
  obtain ⟨z,h,n,o⟩ := (high_level crit f.left p).companion two Hc
    ((card_le_card s).trans small) u
  obtain ⟨a',diff,q⟩ := base.choice p j
  obtain ⟨g,k,keep⟩ := e.rev.move crit p a diff q
  have inc : Hh ⊆ S \ P := sdiff_subset_sdiff Subset.rfl e.left.sub
  have Hg : FourOn G Hh g := ⟨fun _ l => k.bound _ (inc l),
    fun _ l _ m => k.valid _ (inc l) _ (inc m)⟩
  rw [eq] at small
  change (responsiveEnds G W P).card ≤ 2 at small
  obtain ⟨z',h',n',o'⟩ := (high_level crit e.left k).companion two Hg
    ((card_le_card t).trans small) ub
  have one : ((responsiveEnds G W P).erase x).card ≤ 1 := by
    rw [card_erase_of_mem (t ub)]
    omega
  have same := card_le_one.mp one _ (mem_erase.mpr ⟨n,eq ▸ s h⟩) _ (mem_erase.mpr ⟨n',t h'⟩)
  subst z'
  rw [keep z (mem_ends.mp h).1.1,keep x j,update_of_ne n,update_self] at o'
  exact diff (o.symm.trans o')

#print axioms no_source_pair
end ThreeEdges.Boundary
