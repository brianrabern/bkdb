import TriPins

/-! Paired witnesses may enter a triangle twice. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

variable {Y : Finset V}

omit [Fintype V] in
theorem twoCost (l : x ∈ U) (r : y ∈ U) (d : x ≠ y) (Q : Finset V) :
    degIn G Q x + degIn G Q y ≤ ∑ z ∈ U, degIn G Q z := by
  have k : ({x,y} : Finset V) ⊆ U := insert_subset l (singleton_subset_iff.mpr r)
  have b := sum_le_sum_of_subset (f := degIn G Q) k
  rw [sum_pair d] at b
  exact b

omit [Fintype V] [DecidableEq V] in
theorem twiceCost (l : x ∈ U) (r : y ∈ U) (d : x ≠ y) (eq : anchors G Q x = anchors G Q y) :
    degIn G Q x ≤ #(twice G U Q) := by
  apply card_le_card
  intro a m
  have n := eq ▸ m
  refine mem_filter.mpr ⟨(mem_anchors.mp m).1,one_lt_card.mpr
    ⟨x,mem_anchors.mpr ⟨l,(mem_anchors.mp m).2.symm⟩,y,mem_anchors.mpr ⟨r,?_⟩,d⟩⟩
  exact (mem_anchors.mp (show a ∈ anchors G Q y from n)).2.symm

omit [DecidableEq V] in
theorem fourTouches (T : Triple G Q) (b : 4 ≤ ∑ x ∈ U, degIn G Q x) :
    1 ≤ #(twice G U Q) := by
  apply card_pos.mpr
  by_contra n
  have k (a) (i : a ∈ Q) : degIn G U a ≤ 1 := by
    by_contra! t
    exact n ⟨a,mem_filter.mpr ⟨i,t⟩⟩
  rw [reverseSum] at b
  have := sum_le_sum k
  rw [sum_const,smul_eq_mul,T.size] at this
  omega

theorem Choice.save (C : Choice G Y Q f) (sub : Y ⊆ U)
    (m : x ∈ Y) (n : y ∈ Y) (d : x ≠ y) (pos : 0 < degIn G Q x)
    (lt : degIn G Q x < 3) (eq : degIn G Q x = degIn G Q y) :
    2 * #((ask G Y).loss Q f) + 4 * (degIn G Q x - 1) ≤ credit G U Q := by
  unfold credit
  have b := twoCost (G := G) (sub m) (sub n) d Q
  have a := C.lossTwo m pos lt
  by_cases z : 2 ≤ #((ask G Y).loss Q f)
  · have := twiceCost (sub m) (sub n) d (C.coincide m n pos lt eq z)
    omega
  by_cases u : degIn G Q x = 1
  · omega
  have := fourTouches (U := U) C.tri (by omega)
  omega

/-- Pick a nonempty set of low witnesses. In any triangle they meet,
the maximum number of neighbors of a witness is one or two and is
attained by two distinct witnesses. -/
structure Matched (G : SimpleGraph V) [DecidableRel G.Adj] (U Y : Finset V) : Prop where
  sub : Y ⊆ U
  ne : Y.Nonempty
  three : ∀ x ∈ Y, degIn G (highs G) x = 3
  pair : ∀ Q, Triple G Q → (ask G Y).usesQ Q →
    ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ 0 < degIn G Q x ∧ degIn G Q x < 3 ∧
      degIn G Q x = degIn G Q y ∧ ∀ z ∈ Y, degIn G Q z ≤ degIn G Q x

theorem matchedMixed (cap : Cap G)
    (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (m : U ∈ pieces G) (p : Matched G U Y) : Mixed G U := by
  have pay (Q) (T : Triple G Q) (q : (ask G Y).usesQ Q) (x) (i : x ∈ Y) (y) (j : y ∈ Y)
      (d : x ≠ y) (a : 0 < degIn G Q x) (b : degIn G Q x < 3)
      (e : degIn G Q x = degIn G Q y) : saving G U (ask G Y) Q (4 * (degIn G Q x - 1)) :=
    fun f F => Choice.save ⟨cov,F,T,p.three,q⟩ p.sub i j d a b e
  refine ⟨ask G Y,⟨?_,?_,?_⟩,?_⟩
  · rintro f _ ⟨x,i,n⟩
    by_contra bad
    exact n ((available (f := f) cap m (p.sub i)).2 (le_of_not_gt fun t =>
      bad (listCol_of_surplus (allBalanced m).conn (fun _ l => (available cap m l).1) (p.sub i) t)))
  · rintro Q _ n f _ ⟨x,i,b⟩ g _
    refine ⟨x,i,fun inj => b ?_⟩
    have e (y) (l : y ∈ anchors G (highs G) x) : switch Q f g y = f y :=
      ite_eq_right fun r => n ⟨x,i,degIn_pos_iff.mpr ⟨y,r,(mem_anchors.mp l).2⟩⟩
    exact fun a l c k h => inj l k ((e a l).trans (h.trans (e c k).symm))
  · intro Q T f F
    by_cases q : (ask G Y).usesQ Q
    · obtain ⟨x,i,y,j,d,a,b,e,_⟩ := p.pair Q T q
      have := pay Q T q x i y j d a b e f F
      omega
    simp [Request.loss,q]
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨z,h⟩ := p.ne
  refine ⟨z,⟨p.sub h,p.three _ h,fun Q T => ?_⟩,fun _ _ n => ⟨z,h,n⟩⟩
  by_cases q : (ask G Y).usesQ Q
  · obtain ⟨x,i,y,j,d,a,b,e,k⟩ := p.pair Q T q
    have one : degIn G Q x = 1 := by
      by_contra t
      apply no
      have w := pay Q T q x i y j d a b e
      rw [show 4 * (degIn G Q x - 1) = 4 by omega] at w
      exact ⟨Q,T,q,w⟩
    have u := twoCost (G := G) (p.sub i) (p.sub j) d Q
    have t : #(anchors G Q z) ≤ 1 := (k _ h).trans_eq one
    exact ⟨fun _ l _ r v w => card_le_one.mp t _ (mem_anchors.mpr ⟨l,v.symm⟩)
      _ (mem_anchors.mpr ⟨r,w.symm⟩),fun _ => by omega⟩
  exact ⟨fun u l _ _ v _ => (q ⟨z,h,degIn_pos_iff.mpr ⟨u,l,v.symm⟩⟩).elim,
    fun a => (q ⟨z,h,a⟩).elim⟩

theorem matchedColor (cap : Cap G)
    (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q) (ky : DensityFour G)
    (all : ∀ U ∈ pieces G, Possible G U → ∃ Y, Matched G U Y) : G.Colorable 4 := by
  apply mixedColor cov ky
  intro U m r
  obtain ⟨_,p⟩ := all U m r
  exact matchedMixed cap cov m p

end Reopen.Door.Clear.Tri.Signed
