import AgreementCascade

/-! No connected set of residual degree at most four separates
two terminals of a smallest exposed triple. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R D A : Finset V} {x y : V}

omit [Fintype V] in
theorem Shore.shrink (p : Shore G R D x y) : ∃ C ⊆ D, Narrow G R C x y := by
  let F := D.powerset.filter fun C => Shore G R C x y
  obtain ⟨C,a,best⟩ := exists_min_image F Finset.card
    (show F.Nonempty from ⟨D,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,p⟩⟩)
  obtain ⟨k,t⟩ := mem_filter.mp a
  have cd := mem_powerset.mp k
  refine ⟨C,cd,t,?_⟩
  intro i m c
  by_contra fail
  have w : R \ C ⊆ R \ C.erase i := sdiff_subset_sdiff Subset.rfl (erase_subset ..)
  have e : R \ C.erase i ⊆ insert i (R \ C) := by
    intro j n
    obtain ⟨u,v⟩ := mem_sdiff.mp n
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun d =>
      mem_sdiff.mpr ⟨u,fun g => v (mem_erase.mpr ⟨d,g⟩)⟩)
  have q : Shore G R (C.erase i) x y := ⟨t.pin,(erase_subset ..).trans t.sub,c,
    fun _ n => t.lo _ (mem_erase.mp n).2,w t.mx,w t.my,fun z => fail (Reach.mono z e)⟩
  exact (card_erase_lt_of_mem m).not_ge
    (best _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans cd),q⟩))

theorem Shore.descend (p : Shore G R D x y) (h : Least G S) (sub : R ⊂ S)
    (lx : degIn G R x < degIn G S x) (ly : degIn G R y < degIn G S y) :
    ∃ C ⊆ D, C.Nonempty ∧ TriplePin G S (R \ C) := by
  obtain ⟨C,s,t⟩ := p.shrink
  obtain ⟨A,k,rows⟩ := t.three (h.crit.colour_proper sub)
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < A.card by omega)
  refine ⟨C,s,⟨i,(rows _ m).1⟩,?_⟩
  exact t.drop h sub k rows lx ly

def MinimalPins (G : SimpleGraph V) [DecidableRel G.Adj] (S R : Finset V) :=
  R ⊂ S ∧ TriplePin G S R ∧ ∀ W ⊂ R, ¬ TriplePin G S W

omit [Fintype V] [DecidableEq V] in
theorem TriplePin.minimize (a : TriplePin G S R) (sub : R ⊂ S) :
    ∃ W ⊆ R, MinimalPins G S W := by
  let F := R.powerset.filter fun W => TriplePin G S W
  obtain ⟨W,m,best⟩ := exists_min_image F Finset.card
    (show F.Nonempty from ⟨R,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,a⟩⟩)
  obtain ⟨n,g⟩ := mem_filter.mp m
  have s := mem_powerset.mp n
  exact ⟨W,s,Finset.ssubset_of_subset_of_ssubset s sub,g,fun U k t =>
    (card_lt_card k).not_ge (best _ (mem_filter.mpr ⟨mem_powerset.mpr (k.1.trans s),t⟩))⟩

theorem MinimalPins.detour (p : MinimalPins G S R) (h : Least G S)
    (a : ForcedPair G R x y) (lx : degIn G R x < degIn G S x)
    (ly : degIn G R y < degIn G S y) (sub : D ⊆ R) (cn : ConnOn G D)
    (xo : x ∉ D) (yo : y ∉ D) (low : ∀ i ∈ D, degIn G R i ≤ 4) :
    Reach G (R \ D) x y := by
  by_contra fail
  have t : Shore G R D x y := ⟨a,sub,cn,low,mem_sdiff.mpr ⟨a.1,xo⟩,
    mem_sdiff.mpr ⟨a.2.1,yo⟩,fail⟩
  obtain ⟨C,s,n,k⟩ := t.descend h p.1 lx ly
  exact p.2.2 _ (sdiff_ssubset (s.trans sub) n) k

end BK9.V3.Agreement
