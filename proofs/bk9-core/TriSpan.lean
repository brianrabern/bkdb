import TriMatched

/-! Count single-contact pieces in the same units as paired leaf requests. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

variable (W : Span G U Q R)
include W

theorem Span.endHit (n : ¬ListCol G U (lists G f)) (p : Paint G f)
    (X : EndBlock G U A v) : ∃ x ∈ A.erase v, 0 < degIn G Q x := by
  by_contra! none
  obtain ⟨K,z⟩ := blockedTree W.frame W.mem n
  have sub : A.erase v ⊆ U := (erase_subset ..).trans X.subset
  have right (x) (l : x ∈ A.erase v) : anchors G (highs G) x ⊆ R := by
    intro a i
    exact (mem_union.mp (W.sub _ (sub l) i)).resolve_left fun h =>
      (none x l).not_gt (degIn_pos_iff.mpr ⟨a,h,(mem_anchors.mp i).2⟩)
  have ne : (A.erase v).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem X.mem]; have := X.two_le; omega)
  obtain ⟨x,l⟩ := ne
  have some : 0 < degIn G (highs G) x := by
    have i := z x (sub l)
    rw [X.degIn_eq (mem_erase.mp l).2 (mem_erase.mp l).1] at i
    rcases X.clique_or_oddCycle K.gallai with cl|o
    · have := K.cl _ X.subset cl
      have := cl.degIn_add_one (mem_erase.mp l).2
      omega
    rw [o.2.2.2 _ (mem_erase.mp l).2] at i
    omega
  obtain ⟨a,j⟩ := card_pos.mp some
  have i := right _ l j
  have sm : #({a,v} : Finset V) ≤ 2 := by simpa using card_insert_le a ({v} : Finset V)
  obtain ⟨y,u,t⟩ := exists_mem_notMem_of_card_lt_card
    (show #({a,v} : Finset V) < #Q by rw [W.left.size]; omega)
  apply W.frame.robust.three (show (A.erase v).Nonempty from ⟨x,l⟩)
    ⟨y,fun m => pieceLow W.mem (sub m) (highSub W.left u),t⟩ sm
  · apply Finset.disjoint_left.mpr
    intro b h k
    rcases mem_insert.mp k with rfl|e
    · exact pieceLow W.mem (sub h) (highSub W.right i)
    exact (mem_erase.mp h).1 (mem_singleton.mp e)
  intro b h c e
  rcases pieceClosed W.mem (sub h) e with s|d
  · by_cases w : c = v
    · exact .inr (by simp [w])
    exact .inl (mem_erase.mpr ⟨w,X.closed _ (mem_erase.mp h).2 (mem_erase.mp h).1 c s e⟩)
  have uniform := endLists X K.conn (fun _ w => (available W.frame.cap W.mem w).1) n
  have k := mem_anchors.mpr ⟨d,e⟩
  obtain ⟨b',s,g⟩ := extColors p ((uniform _ h).trans (uniform _ l).symm) k
  have eq := W.other _ (sub l) _ (right _ l s) _ i (mem_anchors.mp s).2.symm (mem_anchors.mp j).2.symm
  subst b'
  exact .inr (mem_insert.mpr (.inl (by_contra fun ne =>
    p.2 c d a (highSub W.right i) (W.right.clique (right _ h k) i ne) g.symm)))

theorem Span.twoHits (pos : Possible G U) : 2 ≤ ∑ x ∈ U, degIn G Q x := by
  obtain ⟨f,F,n⟩ := pos
  obtain ⟨K,d⟩ := blockedTree W.frame W.mem n
  have p := (fullMenu W.frame.cov).paint F
  by_cases t : TwoConnOn G U
  · have size : 2 ≤ #U := by
      obtain ⟨x,l⟩ := K.ne
      have := d x l
      have := W.small l
      exact le_trans (show 2 ≤ degIn G U x by omega)
        (card_le_card (show anchors G U x ⊆ U from filter_subset ..))
    obtain ⟨v,l⟩ := K.ne
    have step (a) (i : a ∈ U) := W.endHit n p
      (show EndBlock G U U a from ⟨Subset.refl _,size,t,i,fun _ _ _ _ m _ => m⟩)
    obtain ⟨x,i,h⟩ := step v l
    obtain ⟨y,j,k⟩ := step x (mem_erase.mp i).2
    have := twoCost (G := G) (mem_erase.mp j).2 (mem_erase.mp i).2 (mem_erase.mp j).1 Q
    omega
  obtain ⟨A,v,B,w,X,Y,s⟩ := exists_two_endBlocks K.conn t
  obtain ⟨x,i,h⟩ := W.endHit n p X
  obtain ⟨y,j,k⟩ := W.endHit n p Y
  obtain ⟨l,r⟩ := mem_erase.mp i
  obtain ⟨a,b⟩ := mem_erase.mp j
  have := twoCost (G := G) (X.subset r) (Y.subset b) (s x r l y b a).1 Q
  omega

omit W
variable (P : Trial G U Q R f)
include P

theorem Trial.paid (Z : Rim G U Q R A v a b)
    (all : ∀ x ∈ A.erase v, G.Adj x a ∧ G.Adj x b) :
    a ∈ twice G U Q := by
  have u := (endSize Z.block (P.regOfFull Z all)).1
  have h : A.erase v ⊆ anchors G U a := fun x m => mem_anchors.mpr
    ⟨Z.block.subset (mem_erase.mp m).2,(all x m).1.symm⟩
  have := card_le_card h
  rw [card_erase_of_mem Z.block.mem] at this
  exact mem_filter.mpr ⟨Z.left,by unfold degIn; omega⟩

theorem Trial.doubleOne : 1 ≤ #(twice G U Q) := by
  obtain ⟨A,v,B,w,X,Y,s⟩ := exists_two_endBlocks P.tree.conn P.notBlock
  obtain ⟨a,b,L⟩ := P.rim X
  obtain ⟨c,d,M⟩ := P.rim Y
  rcases P.dichotomy L with t|h
  case inr => exact card_pos.mpr ⟨a,P.paid L h⟩
  rcases P.dichotomy M with z|h
  case inr => exact card_pos.mpr ⟨c,P.paid M h⟩
  obtain ⟨rfl,rfl⟩ := P.reach L.left L.right t M.left M.right z
  obtain ⟨x,i,r⟩ := L.both.1
  obtain ⟨y,j,u⟩ := M.both.1
  obtain ⟨l,k⟩ := mem_erase.mp i
  obtain ⟨n,p⟩ := mem_erase.mp j
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨L.left,one_lt_card.mpr
    ⟨x,mem_anchors.mpr ⟨X.subset k,r.symm⟩,y,mem_anchors.mpr ⟨Y.subset p,u.symm⟩,
      (s x k l y p n).1⟩⟩⟩

theorem Trial.doubleTwo (k : 3 ≤ #(rejects G U Q f)) :
    2 ≤ #(twice G U Q) ∧ #(rejects G U Q f) ≤ 3 := by
  obtain ⟨A,v,B,w,X,Y,s⟩ := exists_two_endBlocks P.tree.conn P.notBlock
  obtain ⟨a,b,L⟩ := P.rim X
  obtain ⟨c,d,M⟩ := P.rim Y
  exact ⟨one_lt_card.mpr ⟨a,P.paid L (P.full L k),c,P.paid M (P.full M k),
    P.distinct k X Y s L M⟩,P.maxThree k X Y s⟩

omit P
include W

theorem Span.bill (pos : Possible G U) (F : Fits G six f) :
    2 * #(rejects G U Q f) ≤ credit G U Q := by
  unfold credit
  have t := W.twoHits pos
  by_cases e : 2 ≤ #(rejects G U Q f)
  · have p : Trial G U Q R f := ⟨W,F,e⟩
    have := p.doubleOne
    by_cases d : 3 ≤ #(rejects G U Q f)
    · obtain ⟨_,_⟩ := p.doubleTwo d
      omega
    omega
  omega

theorem Span.large (k : 6 ≤ ∑ x ∈ U, degIn G Q x) (F : Fits G six f) :
    2 * #(rejects G U Q f) + 4 ≤ credit G U Q := by
  unfold credit
  have u := fourTouches W.left (show 4 ≤ ∑ x ∈ U, degIn G Q x by omega)
  by_cases d : 3 ≤ #(rejects G U Q f)
  · have p : Trial G U Q R f := ⟨W,F,by omega⟩
    obtain ⟨_,_⟩ := p.doubleTwo d
    omega
  omega

theorem Span.whole (k : 4 ≤ ∑ x ∈ U, degIn G Q x) (t : TwoConnOn G U)
    (F : Fits G six f) : 2 * #(rejects G U Q f) + 4 ≤ credit G U Q := by
  unfold credit
  have u := fourTouches W.left k
  by_contra! n
  exact Trial.notBlock (show Trial G U Q R f from ⟨W,F,by omega⟩) t

theorem Span.mass :
    boundaryCount G U = (∑ x ∈ U, degIn G Q x) + ∑ x ∈ U, degIn G R x := by
  rw [boundaryCount,← sum_add_distrib]
  refine sum_congr rfl fun x l => ?_
  have s : anchors G (highs G) x = anchors G (Q ∪ R) x :=
    Subset.antisymm (fun _ m => mem_anchors.mpr ⟨W.sub _ l m,(mem_anchors.mp m).2⟩)
      (fun _ m => mem_anchors.mpr ⟨union_subset (highSub W.left) (highSub W.right)
        (mem_anchors.mp m).1,(mem_anchors.mp m).2⟩)
  rw [← degIn_union (show Disjoint Q R from
    Finset.disjoint_left.mpr fun _ i j => W.off j i),degIn,s]
  rfl

omit W

def LongSpan (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  Sparse G U ∧ (11 ≤ boundaryCount G U ∨ (TwoConnOn G U ∧ 7 ≤ boundaryCount G U))

theorem longMixed (H : Frame G) (m : U ∈ pieces G) (p : Possible G U)
    (w : LongSpan G U) : Mixed G U := by
  have le := w.1.1
  have n : 2 ≤ #(near G U) := by
    by_contra! small
    have count : boundaryCount G U ≤ 9 := by
      have k := budgetNine H (singleton_subset_iff.mpr m)
      simp only [sum_singleton,singleton_biUnion] at k
      omega
    obtain ⟨_,K,_⟩ := possibleInfo H m p
    obtain ⟨f,_,bad⟩ := p
    have d := (blockedTree H m bad).2
    have t := (w.2.resolve_left (by omega)).1
    have cl : CliqueOn G U ∨ OddCycleOn G U := K.gallai _ (Subset.refl _) t
    have lo (x) (l : x ∈ U) : degIn G (highs G) x ≤ 1 := by
      apply card_le_one.mpr
      intro a i b j
      obtain ⟨Q,u,s⟩ := mem_biUnion.mp (coverNear H l i)
      obtain ⟨R,v,z⟩ := mem_biUnion.mp (coverNear H l j)
      have eq := card_le_one.mp (show #(near G U) ≤ 1 by omega) _ u _ v
      subst R
      exact w.1.2 _ u _ l a s b z (mem_anchors.mp i).2.symm (mem_anchors.mp j).2.symm
    obtain ⟨x,h⟩ := K.ne
    rcases cl with c|o
    · have := K.cl _ (Subset.refl _) c
      have k := sum_le_sum lo
      rw [sum_const,smul_eq_mul] at k
      unfold boundaryCount at *
      have := w.2
      unfold boundaryCount at this
      omega
    have := o.2.2.2 x h
    have := d x h
    have := lo x h
    omega
  obtain ⟨Q,R,ne,eq⟩ := card_eq_two.mp (show #(near G U) = 2 by omega)
  have q : Q ∈ near G U := by simp [eq]
  have r : R ∈ near G U := by simp [eq]
  have Z : Span G U Q R := by
    refine ⟨H,m,(mem_filter.mp q).2.1,(mem_filter.mp r).2.1,ne,?_,w.1.2 _ q,w.1.2 _ r⟩
    intro x l a i
    have := coverNear H l i
    simpa [eq] using this
  apply actualMixed
  · intro D l f F
    rw [eq,mem_insert,mem_singleton] at l
    rcases l with rfl|rfl
    · exact Z.bill p F
    exact Z.rev.bill p F
  have h := Z.mass
  rcases w.2 with b|⟨t,b⟩
  · by_cases k : 6 ≤ ∑ x ∈ U, degIn G Q x
    · exact ⟨_,q,fun _ F => Z.large k F⟩
    exact ⟨_,r,fun _ F => Z.rev.large (by omega) F⟩
  by_cases k : 4 ≤ ∑ x ∈ U, degIn G Q x
  · exact ⟨_,q,fun _ F => Z.whole k t F⟩
  exact ⟨_,r,fun _ F => Z.rev.whole (by omega) t F⟩

end Reopen.Door.Clear.Tri.Signed
