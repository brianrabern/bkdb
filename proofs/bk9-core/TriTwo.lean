import TriRingSum

/-! A 3-connected graph cannot be obstructed by two-triangle pieces alone. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

/-- No independence or acyclicity is required of the network of pieces. -/
def Sparse (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  #(near G U) ≤ 2 ∧ ∀ Q ∈ near G U, ∀ x ∈ U, Single G Q x

theorem twoCheap (H : Frame G) (m : U ∈ pieces G) (p : Possible G U)
    (sp : Sparse G U) : Cheap G U := by
  obtain ⟨_,K,cost⟩ := possibleInfo H m p
  intro F fit
  by_cases small : #(near G U) ≤ 1
  · have low (x) (l : x ∈ U) : degIn G (highs G) x ≤ 1 := by
      apply card_le_one.mpr
      intro a i b j
      obtain ⟨Q,u,w⟩ := mem_biUnion.mp (coverNear H l i)
      obtain ⟨R,y,z⟩ := mem_biUnion.mp (coverNear H l j)
      have eq := card_le_one.mp small _ u _ y
      subst R
      exact sp.2 _ u _ l a w b z (mem_anchors.mp i).2.symm (mem_anchors.mp j).2.symm
    obtain ⟨g,t,n⟩ := p
    have z := (blockedTree H m n).2
    have all := (fullMenu H.cov).paint t
    obtain ⟨A,v,X⟩ : ∃ A v, EndBlock G U A v := by
      by_cases b : TwoConnOn G U
      · obtain ⟨x,l⟩ := K.ne
        have d := z x l
        have := low x l
        have bnd := card_le_card (show anchors G U x ⊆ U from filter_subset ..)
        change degIn G U x ≤ #U at bnd
        exact ⟨U,x,Subset.refl _,by omega,b,l,fun _ _ _ _ i _ => i⟩
      obtain ⟨A,v,_,_,k,_⟩ := exists_two_endBlocks K.conn b
      exact ⟨A,v,k⟩
    have ne : (A.erase v).Nonempty := card_pos.mp (by
      rw [card_erase_of_mem X.mem]; have := X.two_le; omega)
    obtain ⟨x,l⟩ := ne
    have xl := X.subset (mem_erase.mp l).2
    have some : 0 < degIn G (highs G) x := by
      have i := z x xl
      rw [X.degIn_eq (mem_erase.mp l).2 (mem_erase.mp l).1] at i
      rcases X.clique_or_oddCycle K.gallai with cl|o
      · have := K.cl _ X.subset cl
        have := cl.degIn_add_one (mem_erase.mp l).2
        omega
      rw [o.2.2.2 _ (mem_erase.mp l).2] at i
      omega
    obtain ⟨a,j,r⟩ := degIn_pos_iff.mp some
    obtain ⟨Q,i,T⟩ := H.cov _ (mem_filter.mp j).2
    have q : Q ∈ near G U := mem_filter.mpr ⟨mem_univ _,T,x,xl,a,i,r⟩
    have sm : #({a,v} : Finset V) ≤ 2 := by simpa using card_insert_le a ({v} : Finset V)
    obtain ⟨y,u,t⟩ := exists_mem_notMem_of_card_lt_card
      (show #({a,v} : Finset V) < #Q by rw [T.size]; omega)
    exfalso
    have sub : A.erase v ⊆ U := (erase_subset ..).trans X.subset
    apply H.robust.three (show (A.erase v).Nonempty from ⟨x,l⟩) ⟨y,fun l => pieceLow m (sub l) (highSub T u),t⟩ sm
    · apply Finset.disjoint_left.mpr
      intro b h k
      rcases mem_insert.mp k with rfl|e
      · exact pieceLow m (sub h) j
      exact (mem_erase.mp h).1 (mem_singleton.mp e)
    intro b h c e
    rcases pieceClosed m (sub h) e with s|d
    · by_cases w : c = v
      · exact .inr (by simp [w])
      exact .inl (mem_erase.mpr ⟨w,X.closed _ (mem_erase.mp h).2 (mem_erase.mp h).1 c s e⟩)
    have uniform := endLists X K.conn (fun _ w => (available H.cap m w).1) n
    obtain ⟨b',s,k⟩ := extColors all ((uniform _ h).trans (uniform _ l).symm)
      (mem_anchors.mpr ⟨d,e⟩)
    have eq := card_le_one.mp (low x xl) _ s a (mem_anchors.mpr ⟨j,r⟩)
    subst b'
    obtain ⟨R,w,z⟩ := mem_biUnion.mp (coverNear H (sub h) (mem_anchors.mpr ⟨d,e⟩))
    have eq := card_le_one.mp small Q q R w
    subst R
    exact .inr (mem_insert.mpr (.inl (by_contra fun ne =>
      all.2 c d a j (T.clique z i ne) k.symm)))
  obtain ⟨Q,R,ne,eq⟩ := card_eq_two.mp (show #(near G U) = 2 by have := sp.1; omega)
  have q : Q ∈ near G U := by simp [eq]
  have r : R ∈ near G U := by simp [eq]
  have W : Span G U Q R := by
    refine ⟨H,m,(mem_filter.mp q).2.1,(mem_filter.mp r).2.1,ne,?_,sp.2 _ q,sp.2 _ r⟩
    intro x l a i
    have := coverNear H l i
    simpa [eq] using this
  have pay {A B} (s : Span G U A B) : 3 * #(rejects G U A (F A)) < boundaryCount G U := by
    rcases (rejects G U A (F A)).eq_empty_or_nonempty with e|l
    · rw [e,card_empty]; omega
    exact strictBill s (fit _) l
  have := pay W
  have := pay W.rev
  rw [eq,sum_pair ne]
  omega

theorem twoColor (H : Frame G) (s : ∀ U ∈ pieces G, Tiled G U → Sparse G U) :
    G.Colorable 4 :=
  chargeColor H fun U m p => twoCheap H m p (s U m (possibleInfo H m p).1)

theorem obstruction (H : Frame G) (n : ¬G.Colorable 4)
    (single : ∀ Q, Triple G Q → ∀ x ∉ Q, Single G Q x) :
    ∃ U ∈ pieces G, Tiled G U ∧ 3 ≤ #(near G U) ∧ Possible G U ∧ ¬Cheap G U := by
  by_contra! no
  apply n
  apply chargeColor H
  intro U m p
  have t := (possibleInfo H m p).1
  by_cases d : 3 ≤ #(near G U)
  · exact no U m t d p
  exact twoCheap H m p ⟨by omega,fun Q q x l =>
    single Q (mem_filter.mp q).2.1 x (fun h => pieceLow m l (highSub (mem_filter.mp q).2.1 h))⟩

end Reopen.Door.Clear.Tri.Signed
