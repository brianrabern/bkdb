import AgreementThird

/-! The third connection can have repeated contacts and its far end need
not be one of the agreeing vertices. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R T C : Finset V} {F : Finset (Finset V)} {x y z : V}

theorem Bundle.reach (p : Bundle G R T F x y) (size : F.card = 2)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (col : ColOn G R 4)
    (zm : z ∈ Common.off R T x y) (xz : ¬ G.Adj x z) (yz : ¬ G.Adj y z)
    (cs : C ⊆ Common.off R T x y) (zo : z ∉ C) (cn : ConnOn G C)
    (small : ∀ i ∈ C, degIn G (insert x (Common.off R T x y)) i ≤ 4)
    (cx : 0 < degIn G C x) (cz : 0 < degIn G C z) (cy : degIn G C y = 0) :
    4 ≤ degIn G (Common.off R T x y) z := by
  let W := Common.off R T x y
  obtain ⟨D,s,c,l,r⟩ := trim cn cx cz
  have sub : D ⊆ insert x W := (s.trans cs).trans (subset_insert ..)
  have xw : x ∉ W := by simp [W,Common.off]
  have zx : z ≠ x := fun e => xw (e ▸ zm)
  have piece : Piece G (insert x W) D D :=
    ⟨sub,Finset.Subset.refl _,c,fun _ _ _ m _ => m,fun _ m => small _ (s m)⟩
  have q : Bundle G (insert x W) D {D} x z := by
    refine ⟨sub,mem_sdiff.mpr ⟨mem_insert_self ..,fun m => xw (cs (s m))⟩,
      mem_sdiff.mpr ⟨mem_insert_of_mem zm,fun m => zo (s m)⟩,zx.symm,xz,?_,?_,?_,?_,?_⟩
    · simp
    · intro A m B n d
      exact (d ((mem_singleton.mp m).trans (mem_singleton.mp n).symm)).elim
    · simpa using piece
    · simpa using l
    simpa using r
  exact p.third size dx dy a col q (Nat.eq_zero_of_le_zero ((degIn_mono s y).trans cy.le)) yz

theorem Bundle.noThird (p : Bundle G R T F x y) (size : F.card = 2)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (col : ColOn G R 4)
    (zm : z ∈ Common.off R T x y) (xz : ¬ G.Adj x z) (yz : ¬ G.Adj y z)
    (dz : degIn G R z ≤ 4) (hit : 0 < degIn G T z)
    (cs : C ⊆ Common.off R T x y) (zo : z ∉ C) (cn : ConnOn G C)
    (small : ∀ i ∈ C, degIn G R i ≤ 4)
    (cx : 0 < degIn G C x) (cz : 0 < degIn G C z) : 0 < degIn G C y := by
  by_contra! bad
  have dom : insert x (Common.off R T x y) ⊆ R :=
    insert_subset (mem_sdiff.mp p.mx).1 (sdiff_subset.trans sdiff_subset)
  have k := p.reach size dx dy a col zm xz yz cs zo cn
    (fun i m => (degIn_mono dom i).trans (small i m)) cx cz (by omega)
  have w := k.trans (degIn_mono (G := G) (show Common.off R T x y ⊆ R \ T from sdiff_subset) z)
  have u := degIn_union (G := G) (disjoint_sdiff (s := T) (t := R)) z
  rw [union_sdiff_of_subset p.sub] at u
  omega
end BK9.V3.Agreement
