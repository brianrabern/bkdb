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

theorem backedColor (cap : Cap G) (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (ky : DensityFour G)
    (rep : ∀ U ∈ pieces G, Possible G U → ∃ x, Backed G U x) :
    G.Colorable 4 := by
  rcases isEmpty_or_nonempty V with empty|nv
  · exact ⟨⟨fun x => isEmptyElim x,fun {x} => isEmptyElim x⟩⟩
  obtain ⟨v⟩ := nv
  let J := (pieces G).filter (Possible G)
  have sub : J ⊆ pieces G := filter_subset ..
  have pick (U) : ∃ x, U ∈ J → Backed G U x := by
    by_cases h : U ∈ J
    · obtain ⟨x,m⟩ := rep _ (sub h) (mem_filter.mp h).2
      exact ⟨x,fun _ => m⟩
    exact ⟨v,fun m => (h m).elim⟩
  choose r hr using pick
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
  apply finish ((fullMenu cov).paint F)
  intro U m
  by_contra bad
  have j : U ∈ J := mem_filter.mpr ⟨m,g,F,bad⟩
  have x := (hr U j).1
  have u := (hr U j).2.1
  have i := mem_union_right (highs G) (show r U ∈ X from mem_image_of_mem _ j)
  have le : 2 ≤ #(lists G g (r U)) := by
    have distinct : 3 ≠ g (r U) := (b _ i).ne.symm
    rw [← card_pair distinct]
    apply card_le_card
    refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
    · refine mem_sdiff.mpr ⟨mem_range.mpr (by decide),?_⟩
      rintro l
      obtain ⟨y,k,e⟩ := mem_image.mp l
      exact (b _ (mem_union_left X (mem_anchors.mp k).1)).ne e
    refine mem_sdiff.mpr ⟨mem_range.mpr ((b _ i).trans (by decide)),?_⟩
    rintro l
    obtain ⟨y,k,e⟩ := mem_image.mp l
    exact h _ i _ (mem_union_left X (mem_anchors.mp k).1) (mem_anchors.mp k).2 e.symm
  have d := (splitDegree m x).1
  have ne : G.degree (r U) ≠ 5 := fun e => pieceLow m x (mem_filter.mpr ⟨mem_univ _,e⟩)
  have := cap (r U)
  exact bad (listCol_of_surplus (allBalanced m).conn (fun _ l => (available cap m l).1)
    x (by omega))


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
