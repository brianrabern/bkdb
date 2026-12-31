import BoundaryIndependent
import FourCut

/-! # At most two high triangles between a fixed pair of low components -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}


theorem Passage.free (e : Passage G S D P x) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2) :
    FreeAt G ((S \ D) \ P) x := by
  have i := (mem_filter.mp e.port).1
  have j := mem_sdiff.mp i
  refine ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨j.1,fun h => j.2 (e.left.sub h)⟩,
    fun h => j.2 (e.right.sub h)⟩,le_trans (card_le_card ?_) (two _ i)⟩
  intro v h
  obtain ⟨h,a⟩ := mem_anchors.mp h
  obtain ⟨l,m⟩ := mem_sdiff.mp h
  obtain ⟨k,n⟩ := mem_sdiff.mp l
  exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨k,fun g => (e.cover v g a).elim n m⟩,a⟩

theorem Passage.sensitive (e : Passage G S D P x) (crit : CriticalOn G S)
    (r : Responsive G D x) : Sensitive G (S \ D) P x := by
  obtain ⟨w,k,h⟩ := r
  refine ⟨_,exterior crit e.left.sub e.left.nonempty k,fun v i => ?_,h⟩
  exact sum_eq_zero fun _ j => ite_eq_right fun a =>
    e.ne (e.left.unique e.right (e.left.closed _ j _ (e.right.sub i) a) i)

theorem Passage.piece (e : Passage G S D P x) :
    P ⊆ S \ D ∧ Piece G ((S \ D) \ P) P := by
  have inc : P ⊆ S \ D := fun _ i =>
    mem_sdiff.mpr ⟨low_sub (e.right.sub i),fun j => e.ne (e.left.unique e.right j i)⟩
  refine ⟨inc,e.right.nonempty,e.right.conn,fun v i => ?_⟩
  change degIn G P v + degIn G ((S \ D) \ P) v ≤ _
  rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset inc,card_range]
  exact (degIn_mono (G := G) sdiff_subset v).trans (mem_filter.mp (e.right.sub i)).2.le

theorem no_parallel_independent (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (size : T.card = 3)
    (ind : ∀ i ∈ T, ∀ j ∈ T, ¬G.Adj i j)
    (all : ∀ i ∈ T, Passage G S D P i) : False := by
  have two := fun v i => (tri v i).le
  obtain ⟨x,k⟩ := card_pos.mp (show 0 < T.card by omega)
  have go (U W) (a : ∀ i ∈ T, Passage G S U W i)
      (h : ∀ i ∈ T, Responsive G U i) : False := by
    have e := a x k
    have b : Base G S U := ⟨crit,e.left.sub,e.left.nonempty,two⟩
    obtain ⟨c,l⟩ := b.start
    exact no_independent_three e.piece.2 e.piece.1 l size ind
      (fun i j => (a i j).free two) (fun i j => (a i j).sensitive crit (h i j))
  by_cases h : ∀ i ∈ T, Responsive G D i
  · exact go D P all h
  push Not at h
  obtain ⟨y,i,n⟩ := h
  have r := ((all y i).asymmetric deg tri n).2.2
  apply go P D (fun j m => (all j m).rev)
  intro j m
  by_contra z
  have q := ((all j m).rev.asymmetric deg tri z).2.2
  exact n ((all y i).reverse_response crit two r (.single ⟨j,(all j m).rev,q⟩))

open ThreeEdges.Cut

theorem cluster_bound (m : Core G S) (sub : T ⊆ Hh)
    (clique : ∀ U ⊆ T, U.card = 3 → (∀ i ∈ U, ∀ j ∈ U, i ≠ j → G.Adj i j) → False)
    (independent : ∀ U ⊆ T, U.card = 3 → (∀ i ∈ U, ∀ j ∈ U, ¬G.Adj i j) → False) :
    T.card ≤ 4 ∧ (T.card = 4 → ∀ i ∈ T, ∃ j ∈ T, G.Adj i j) := by
  let N (x) := insert x (anchors G T x)
  have small (x) (i : x ∈ T) : (N x).card ≤ 2 := by
    by_contra! k
    obtain ⟨U,l,s⟩ := exists_subset_card_eq (show 3 ≤ (N x).card by omega)
    have a : N x ⊆ T := insert_subset i (filter_subset ..)
    apply clique U (l.trans a) s
    intro v j w h n
    have u := high m (sub (a (l j)))
    have b := high m (sub (a (l h)))
    rcases mem_insert.mp (l j) with rfl|r
    · exact (mem_anchors.mp ((mem_insert.mp (l h)).resolve_left n.symm)).2
    rcases mem_insert.mp (l h) with rfl|q
    · exact (mem_anchors.mp r).2.symm
    exact m.cluster _ _ _ u b (high m (sub i)) n (mem_anchors.mp r).2.symm (mem_anchors.mp q).2.symm
  have bound (x) (i : x ∈ T) : T.card ≤ (N x).card + 2 := by
    by_cases incl : T ⊆ N x
    · exact (card_le_card incl).trans (by omega)
    obtain ⟨y,j,r⟩ := not_subset.mp incl
    have l : T ⊆ N x ∪ N y := by
      intro z h
      by_contra k
      have f : z ∉ N x := fun l => k (mem_union_left _ l)
      have g : z ∉ N y := fun l => k (mem_union_right _ l)
      simp only [N,mem_insert,mem_anchors,h,j,true_and,not_or] at r f g
      have size : (insert x ({y,z} : Finset V)).card = 3 :=
        card_eq_three.mpr ⟨x,y,z,Ne.symm r.1,Ne.symm f.1,Ne.symm g.1,rfl⟩
      apply independent _ (insert_subset i (insert_subset j (singleton_subset_iff.mpr h))) size
      simp only [mem_insert,mem_singleton]
      intro u q v t
      rcases q with rfl|rfl|rfl <;> rcases t with rfl|rfl|rfl <;>
        first | exact fun e => e.ne rfl | exact r.2 | exact f.2 | exact g.2 |
          exact fun e => r.2 e.symm | exact fun e => f.2 e.symm | exact fun e => g.2 e.symm
    exact (card_le_card l).trans ((card_union_le ..).trans (Nat.add_le_add_left (small y j) _))
  constructor
  · by_contra! k
    obtain ⟨x,i⟩ := card_pos.mp (show 0 < T.card by omega)
    have := small _ i
    have := bound _ i
    omega
  intro l i j
  by_contra! n
  have e : N i = {i} := by
    ext y
    simp only [N,mem_insert,mem_anchors,mem_singleton]
    exact or_iff_left (fun h => n y h.1 h.2)
  have h := bound i j
  rw [e,card_singleton] at h
  omega

theorem parallel_bound (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (all : ∀ i ∈ T, Passage G S D P i) :
    T.card ≤ 4 ∧ (T.card = 4 → ∀ i ∈ T, ∃ j ∈ T, G.Adj i j) := by
  have sub : T ⊆ Hh := fun v i => (mem_filter.mp (all v i).port).1
  exact cluster_bound m sub
    (fun _ l s q => no_parallel_triangle m.crit m.degree tri s q (fun v j => all v (l j)))
    (fun _ l s q => no_parallel_independent m.crit m.degree tri s q (fun v j => all v (l j)))

end ThreeEdges.Boundary
