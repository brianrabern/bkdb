import TriRowCost

/-! A second contact at every chosen triangle pays for a whole component. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

def Backed (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) :=
  x ∈ U ∧ degIn G (highs G) x = 3 ∧
  ∀ Q, Triple G Q → Single G Q x ∧
    (0 < degIn G Q x → 2 ≤ ∑ y ∈ U, degIn G Q y)

theorem backedFamily (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (ky : DensityFour G) {J : Finset (Finset V)} (sub : J ⊆ pieces G)
    (Pick : Finset V → V → Prop) (rep : ∀ U ∈ J, ∃ x, Backed G U x ∧ Pick U x) :
    ∃ g, Fits G six g ∧ ∀ U ∈ J, ∃ x, Pick U x ∧
      ¬Set.InjOn g ↑(anchors G (highs G) x) := by
  rcases isEmpty_or_nonempty V with empty|nv
  · obtain ⟨g,F⟩ := (fullMenu cov).start
    exact ⟨g,F,fun U m => (rep _ m).elim fun x _ => isEmptyElim x⟩
  obtain ⟨v⟩ := nv
  have pick (U) : ∃ x, U ∈ J → Backed G U x ∧ Pick U x := by
    by_cases h : U ∈ J
    · obtain ⟨x,m⟩ := rep _ h
      exact ⟨x,fun _ => m⟩
    exact ⟨v,fun m => (h m).elim⟩
  choose r hrp using pick
  have hr (U) (m : U ∈ J) := (hrp U m).1
  let X := J.image r
  have low : ∀ x ∈ X, x ∉ highs G := by
    intro x m
    obtain ⟨U,l,rfl⟩ := mem_image.mp m
    exact pieceLow (sub l) (hr _ l).1
  have three : ∀ x ∈ X, degIn G (highs G) x = 3 := by
    intro x m
    obtain ⟨U,l,rfl⟩ := mem_image.mp m
    exact (hr _ l).2.1
  have single : ∀ Q, Triple G Q → ∀ x ∈ X, Single G Q x := by
    intro Q t x m
    obtain ⟨U,l,rfl⟩ := mem_image.mp m
    exact ((hr _ l).2.2 _ t).1
  have ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y := by
    intro x m y l e
    obtain ⟨A,i,rfl⟩ := mem_image.mp m
    obtain ⟨B,j,rfl⟩ := mem_image.mp l
    have a := (pieceClosed (sub i) (hr _ i).1 e).resolve_right (low _ (mem_image_of_mem _ j))
    have d : A ≠ B := fun k => e.ne (congrArg r k)
    exact Finset.disjoint_left.mp (piecesDisjoint sub i j d) a (hr _ j).1
  have bound (Q) (t : Triple G Q) : (∑ x ∈ Q, degIn G X x) ≤ 4 := by
    have localCost (U) (m : U ∈ J) : 2 * degIn G Q (r U) ≤ ∑ y ∈ U, degIn G Q y := by
      have a := (hr _ m).2.2 _ t
      have k : degIn G Q (r U) ≤ 1 := card_le_one.mpr fun _ i _ j =>
        a.1 _ (mem_anchors.mp i).1 _ (mem_anchors.mp j).1 (mem_anchors.mp i).2.symm
          (mem_anchors.mp j).2.symm
      by_cases l : 0 < degIn G Q (r U)
      · have := a.2 l
        omega
      omega
    have b := ninePerTriangle sub t
    rw [sum_biUnion (piecesDisjoint sub)] at b
    have a := sum_le_sum localCost
    rw [← mul_sum] at a
    have inj : Set.InjOn r ↑J := fun A i B j eq => by_contra fun ne =>
      Finset.disjoint_left.mp (piecesDisjoint sub i j ne) (hr A i).1
        (show r A ∈ B from eq.symm ▸ (hr B j).1)
    unfold X
    rw [reverseSum,sum_image inj]
    have k : 2 * (∑ U ∈ J, degIn G Q (r U)) ≤ 9 := a.trans b
    omega
  obtain ⟨g,b,h⟩ := fourPerTriangle cov ky low three ind single bound
  have F : Fits G six g := by
    intro Q t
    let p : Q → Fin (Fintype.card Q) := fun x => ⟨g x,by
      rw [Fintype.card_coe,t.size]; exact b _ (mem_union_left _ (highSub t x.property))⟩
    have inj : Injective p := by
      intro x y e
      apply Subtype.ext
      by_contra n
      exact h _ (mem_union_left _ (highSub t x.property)) _
        (mem_union_left _ (highSub t y.property)) (t.clique x.property y.property n)
        (congrArg Fin.val e)
    let q := p ∘ (Fintype.equivFin Q).symm
    let u : Equiv.Perm Q := (Fintype.equivFin Q).trans
      ((Equiv.ofBijective q (Finite.injective_iff_bijective.mp (inj.comp (Fintype.equivFin Q).symm.injective))).trans
        (Fintype.equivFin Q).symm)
    refine ⟨permute Q u,mem_image_of_mem _ (mem_univ _),fun x l => ?_⟩
    simp [permute,l,u,q,p]
  refine ⟨g,F,fun U j => ⟨r U,(hrp U j).2,fun inj => ?_⟩⟩
  have i := mem_union_right (highs G) (show r U ∈ X from mem_image_of_mem _ j)
  have t : (anchors G (highs G) (r U)).image g ⊆ (range 3).erase (g (r U)) := by
    intro c a
    obtain ⟨y,l,rfl⟩ := mem_image.mp a
    have d := mem_union_left X (mem_anchors.mp l).1
    exact mem_erase.mpr ⟨(h _ i _ d (mem_anchors.mp l).2).symm,mem_range.mpr (b _ d)⟩
  have u := card_le_card t
  rw [card_image_iff.mpr inj,card_erase_of_mem (mem_range.mpr (b _ i)),card_range] at u
  change degIn G (highs G) (r U) ≤ 3 - 1 at u
  rw [(hr _ j).2.1] at u
  omega

theorem backedColor (cap : Cap G) (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (ky : DensityFour G)
    (rep : ∀ U ∈ pieces G, Possible G U → ∃ x, Backed G U x) :
    G.Colorable 4 := by
  obtain ⟨g,F,h⟩ := backedFamily cov ky (filter_subset (Possible G) (pieces G))
    (Backed G) (fun U m => (rep _ (mem_filter.mp m).1 (mem_filter.mp m).2).imp fun _ b => ⟨b,b⟩)
  apply finish ((fullMenu cov).paint F)
  intro U m
  by_contra bad
  obtain ⟨x,b,n⟩ := h U (mem_filter.mpr ⟨m,g,F,bad⟩)
  exact n ((available (f := g) cap m b.1).2 (le_of_not_gt fun t =>
    bad (listCol_of_surplus (allBalanced m).conn (fun _ l => (available cap m l).1) b.1 t)))

theorem leafHits (H : Frame G) (m : U ∈ pieces G) (p : Possible G U)
    (one : ∀ Q ∈ near G U, ∀ z ∈ U, Single G Q z)
    (le : #(near G U) ≤ 3) (i : x ∈ U) (d : degIn G U x = 1) :
    degIn G (highs G) x = 3 ∧ ∀ Q ∈ near G U, 0 < degIn G Q x := by
  obtain ⟨_,_,n⟩ := p
  have t := (blockedTree H m n).2 x i
  have k : degIn G (highs G) x = 3 := by omega
  refine ⟨k,fun Q l => ?_⟩
  by_contra! b
  let J := (near G U).erase Q
  have s : anchors G (highs G) x ⊆ J.biUnion (fun R => anchors G R x) := by
    intro y j
    obtain ⟨R,r,h⟩ := mem_biUnion.mp (coverNear H i j)
    have e := (mem_anchors.mp j).2
    have ne : R ≠ Q := by
      rintro rfl
      exact (degIn_pos_iff.mpr ⟨_,h,e⟩).not_ge b
    exact mem_biUnion.mpr ⟨R,mem_erase.mpr ⟨ne,r⟩,mem_anchors.mpr ⟨h,e⟩⟩
  have a (R) (r : R ∈ J) : #(anchors G R x) ≤ 1 := card_le_one.mpr fun _ u _ v =>
    one R (mem_erase.mp r).2 x i _ (mem_anchors.mp u).1 _ (mem_anchors.mp v).1
      (mem_anchors.mp u).2.symm (mem_anchors.mp v).2.symm
  have r := (card_le_card s).trans (card_biUnion_le.trans (sum_le_sum a))
  unfold J at r
  rw [sum_const,smul_eq_mul,card_erase_of_mem l] at r
  unfold degIn at k
  omega

theorem leafColor (H : Frame G) (ky : DensityFour G)
    (leaves : ∀ U ∈ pieces G, Tiled G U →
      #(near G U) ≤ 3 ∧ (∀ Q ∈ near G U, ∀ z ∈ U, Single G Q z) ∧
      ∃ x ∈ U, degIn G U x = 1 ∧ ∃ y ∈ U, degIn G U y = 1 ∧ x ≠ y) :
    G.Colorable 4 := by
  apply backedColor H.cap H.cov ky
  intro U m p
  obtain ⟨le,one,x,i,d,y,j,e,ne⟩ := leaves _ m (possibleInfo H m p).1
  obtain ⟨k,t⟩ := leafHits H m p one le i d
  have w := (leafHits H m p one le j e).2
  refine ⟨x,i,k,fun Q B => ?_⟩
  have hit (a : V) (l : a ∈ Q) (h : G.Adj a x) : Q ∈ near G U :=
    mem_filter.mpr ⟨mem_univ _,B,x,i,a,l,h.symm⟩
  refine ⟨fun a l b u r => one Q (hit _ l r) x i a l b u r,fun h => ?_⟩
  obtain ⟨a,l,r⟩ := degIn_pos_iff.mp h
  have b := w Q (hit _ l r.symm)
  have s : ({x,y} : Finset V) ⊆ U := insert_subset i (singleton_subset_iff.mpr j)
  have v := sum_le_sum_of_subset (f := degIn G Q) s
  rw [sum_pair ne] at v
  omega

end Reopen.Door.Clear.Tri.Signed
