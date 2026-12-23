import StaticProjection

/-! # IX §3. Extracting the projection after one added edge -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] [DecidableRel H.Adj] {S R X : Finset V}
variable {P : Finset (Finset V)} {x y : V}

/-- All genuinely new edges form exactly the star from x to B. -/
structure NewStar (G H : SimpleGraph V) (X : Finset V) (x : V) (B : Finset V) : Prop where
  center : x ∈ X
  sub : B ⊆ X
  out : x ∉ B
  edges : ∀ u ∈ X, ∀ v ∈ X, (H.Adj u v ∧ ¬ G.Adj u v) ↔
    (u = x ∧ v ∈ B) ∨ (v = x ∧ u ∈ B)

namespace NewStar
variable {B : Finset V} (e : NewStar G H X x B)
include e

theorem number : removed H G X = B.card := by
  let a : (↑X : Set V) := ⟨x,e.center⟩
  let f (u : (↑B : Set V)) : Sym2 (↑X : Set V) :=
    s(a,(⟨u.1,e.sub u.2⟩ : (↑X : Set V)))
  have inj : Function.Injective f := by
    intro u v eq
    unfold f at eq
    have h := Sym2.eq_iff.mp eq
    simp only [a,Subtype.mk.injEq] at h
    apply Subtype.ext
    grind
  have eq : (H.induce (↑X : Set V)).edgeFinset \ (G.induce (↑X : Set V)).edgeFinset =
      (univ.image f) := by
    ext p
    induction p using Sym2.inductionOn with
    | _ u v =>
      rw [mem_sdiff,mem_edgeFinset,mem_edgeSet,induce_adj,mem_edgeFinset,mem_edgeSet,
        induce_adj,e.edges _ u.2 _ v.2,mem_image]
      constructor
      · rintro (⟨hu,hv⟩ | ⟨hv,hu⟩)
        · exact ⟨⟨v.1,hv⟩,mem_univ _,Sym2.eq_iff.mpr (.inl ⟨Subtype.ext hu.symm,rfl⟩)⟩
        · exact ⟨⟨u.1,hu⟩,mem_univ _,Sym2.eq_iff.mpr (.inr ⟨Subtype.ext hv.symm,rfl⟩)⟩
      · rintro ⟨b,_,k⟩
        unfold f at k
        rcases Sym2.eq_iff.mp k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact .inl ⟨rfl,b.2⟩
        · exact .inr ⟨rfl,b.2⟩
  rw [removed,eq,card_image_of_injective _ inj,card_univ]
  exact Fintype.card_coe B

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem high_ends (xc : x ∈ highs G S) (bs : B ⊆ highs G S) :
    ∀ v ∈ X, ∀ u ∈ X, H.Adj v u → ¬ G.Adj v u → v ∈ highs G S := by
  intro v hv u hu h no
  rcases (e.edges v hv u hu).mp ⟨h,no⟩ with ⟨rfl,_⟩ | ⟨_,k⟩
  · exact xc
  · exact bs k

end NewStar

/-- A pair forced to agree on R gives a critical subgraph on some X within R.
The one-edge count and absence of omitted old edges are conclusions. -/
theorem project_one [Finite V] (m : StaticCore G S P) (sub : R ⊂ S)
    (fx : x ∈ highs G S) (fy : y ∈ highs G S) (forced : ForcedPair G R x y) :
    ∃ X ⊆ R, ∃ H, Projection G S H X ∧ OneMissing G H X x y ∧
      ∀ [DecidableRel H.Adj], removed H G X = 1 ∧ removed G H X = 0 := by
  classical
  have col := m.critical.colour_proper sub
  have h := forced.missing col
  obtain ⟨X,xr,H,le,crit,_⟩ := exists_criticalOn (h.bad forced)
  have added : ∃ u ∈ X, ∃ v ∈ X, H.Adj u v ∧ ¬ G.Adj u v := by
    by_contra! no
    exact crit.bad (colOn_of_subgraph col xr no)
  have only (u) (hu : u ∈ X) (v) (hv : v ∈ X) (e : H.Adj u v) (no : ¬ G.Adj u v) :
      (u = x ∧ v = y) ∨ (u = y ∧ v = x) :=
    Sym2.eq_iff.mp (((h.adj _ (xr hu) _ (xr hv)).mp (le e)).resolve_left no)
  obtain ⟨u,hu,v,hv,e,no⟩ := added
  obtain ⟨hx,hy,edge⟩ : x ∈ X ∧ y ∈ X ∧ H.Adj x y := by
    rcases only u hu v hv e no with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hu,hv,e⟩
    · exact ⟨hv,hu,e.symm⟩
  have star : NewStar G H X x {y} := by
    refine ⟨hx,singleton_subset_iff.mpr hy,by simp [h.ne],?_⟩
    intro i hi j hj
    simp only [mem_singleton]
    constructor
    · rintro ⟨e',no'⟩
      exact (only i hi j hj e' no').imp_right And.symm
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨edge,h.missing⟩
      · exact ⟨edge.symm,fun k => h.missing k.symm⟩
  have p : Projection G S H X := ⟨Finset.ssubset_of_subset_of_ssubset xr sub,crit,
    star.high_ends fx (singleton_subset_iff.mpr fy)⟩
  have count [DecidableRel H.Adj] : removed H G X = 1 ∧ removed G H X = 0 := by
    have one := star.number.trans (card_singleton _)
    exact ⟨one,(p.one_bounds m one).2.2.1⟩
  refine ⟨X,xr,H,p,⟨hx,hy,h.ne,h.missing,?_⟩,fun {_} => count⟩
  intro i hi j hj
  constructor
  · exact fun k => (h.adj _ (xr hi) _ (xr hj)).mp (le k)
  · rintro (old | pair)
    · exact no_removed count.2 hi hj old
    · rcases Sym2.eq_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact edge
      · exact edge.symm

end BK9.V3.Static
