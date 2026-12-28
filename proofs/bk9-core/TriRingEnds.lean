import TriRing

/-! Two bad permutations restrict each end block to two external vertices. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

theorem blockedTree (H : Frame G) (m : U ∈ pieces G) (bad : ¬ListCol G U (lists G f)) :
    Tree G U ∧ ∀ x ∈ U, degIn G U x + degIn G (highs G) x = 4 := by
  obtain ⟨r,_,eq⟩ := mem_image.mp m
  have ne : U.Nonempty := eq ▸ (show (region G (bottom G) r).Nonempty from ⟨r,inRegion.mpr .refl⟩)
  have conn := (allBalanced m).conn
  have sz := fun x l => (available (f := f) H.cap m (x := x) l).1
  have deg (x) (l : x ∈ U) : degIn G U x + degIn G (highs G) x = 4 := by
    have e := (splitDegree m l).1
    have lo : G.degree x ≠ 5 := fun d => pieceLow m l (mem_filter.mpr ⟨mem_univ _,d⟩)
    have := H.cap x
    have t := le_of_not_gt fun n => bad (listCol_of_surplus conn sz l n)
    have a := le_card_sdiff ((anchors G (highs G) x).image f) (range 4)
    rw [card_range] at a
    have := card_image_le (s := anchors G (highs G) x) (f := f)
    unfold lists at t
    unfold degIn at *
    omega
  refine ⟨⟨ne,conn,?_,fun x l => by have := deg x l; omega,?_⟩,deg⟩
  · intro S sub t
    by_contra! n
    have a : S.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      subst S
      exact n.1 (by simp [CliqueOn])
    obtain ⟨g,u,v⟩ := listCol_sdiff conn sub a sz
    exact bad (glue u v (listCol_of_twoConn t n.1 n.2
      (fun _ h => card_left sub g (sz _ (sub h)))))
  intro S _ cl
  by_contra! big
  obtain ⟨A,s,n⟩ := exists_subset_card_eq (show 5 ≤ #S from big)
  exact H.free A ⟨fun _ a _ b d => cl _ (s a) _ (s b) d,n⟩

omit [DecidableRel G.Adj] [Fintype V] in
theorem cutEnd (P : EndBlock G U A v) : SplitAt G U A (U \ A.erase v) v := by
  have l := P.subset P.mem
  refine ⟨?_,?_,P.closed,?_⟩
  · ext x
    simp only [mem_union,mem_sdiff,mem_erase]
    exact ⟨fun h => h.elim (fun a => P.subset a) And.left,fun m => by tauto⟩
  · ext x
    simp only [mem_inter,mem_sdiff,mem_erase,mem_singleton]
    grind [EndBlock.mem]
  intro x m d y h e
  refine mem_sdiff.mpr ⟨h,fun k => ?_⟩
  obtain ⟨n,b⟩ := mem_erase.mp k
  exact (mem_sdiff.mp m).2 (mem_erase.mpr ⟨d,P.closed _ b n _ (mem_sdiff.mp m).1 e.symm⟩)

omit [Fintype V] in
theorem endLists (P : EndBlock G U A v) (conn : ConnOn G U)
    (sz : ∀ x ∈ U, degIn G U x ≤ #(L x)) (bad : ¬ListCol G U L) :
    ∀ x ∈ A.erase v, L x = blocked G A L v := by
  have t := (exactSplit (cutEnd P) conn sz bad).2
  obtain ⟨_,k⟩ := lists_equal P.twoConn ⟨v,P.mem⟩ t (fails P.mem)
  intro x m
  obtain ⟨n,l⟩ := mem_erase.mp m
  simpa only [restrictAt,update_of_ne n,update_self] using ((k _ l).1.trans (k _ P.mem).1.symm)

structure Rim (G : SimpleGraph V) [DecidableRel G.Adj] (U Q R A : Finset V)
    (v a b : V) : Prop where
  block : EndBlock G U A v
  left : a ∈ Q
  right : b ∈ R
  cover : ∀ x ∈ A.erase v, anchors G (highs G) x ⊆ {a,b}
  both : (∃ x ∈ A.erase v, G.Adj x a) ∧ (∃ x ∈ A.erase v, G.Adj x b)

variable (P : Trial G U Q R f)
include P

theorem Trial.tree : Tree G U := by
  obtain ⟨_,m⟩ := P.spare
  exact (blockedTree P.frame P.mem (mem_filter.mp m).2).1

theorem Trial.deg (l : x ∈ U) : degIn G U x + degIn G (highs G) x = 4 := by
  obtain ⟨_,m⟩ := P.spare
  exact (blockedTree P.frame P.mem (mem_filter.mp m).2).2 x l

theorem Trial.uniform (B : EndBlock G U A v) : Uniform G U Q (A.erase v) f := by
  intro g l x m y n
  have k := endLists B P.tree.conn (fun _ h => (available P.frame.cap P.mem h).1)
    (mem_filter.mp l).2
  exact (k _ m).trans (k _ n).symm

theorem Trial.rim (B : EndBlock G U A v) : ∃ a b, Rim G U Q R A v a b := by
  have s : A.erase v ⊆ U := (erase_subset ..).trans B.subset
  obtain ⟨a,i,b,j,t⟩ := P.twoPorts (P.uniform B) s
  have ne : (A.erase v).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem B.mem]; have := B.two_le; omega)
  have need (z) (l : z ∈ highs G) (h : ∀ x ∈ A.erase v, anchors G (highs G) x ⊆ {z}) : False := by
    have sm : #({z,v} : Finset V) ≤ 2 := by simpa using card_insert_le z ({v} : Finset V)
    apply P.frame.robust.three ne (P.outside sm |>.imp fun _ r => ⟨fun m => r.1 (s m),r.2⟩) sm
    · apply Finset.disjoint_left.mpr
      intro x m k
      rcases mem_insert.mp k with rfl|e
      · exact pieceLow P.mem (s m) l
      exact (mem_erase.mp m).1 (mem_singleton.mp e)
    intro x m y e
    rcases pieceClosed P.mem (s m) e with r|p
    · by_cases d : y = v
      · exact .inr (by simp [d])
      exact .inl (mem_erase.mpr ⟨d,B.closed _ (mem_erase.mp m).2 (mem_erase.mp m).1 _ r e⟩)
    exact .inr (mem_insert.mpr (.inl (mem_singleton.mp (h x m (mem_anchors.mpr ⟨p,e⟩)))))
  refine ⟨a,b,B,i,j,t,?_,?_⟩
  · by_contra! n
    apply need b (highSub P.right j)
    intro x m y k
    exact (mem_insert.mp (t _ m k)).resolve_left (fun d => n x m (d ▸ (mem_anchors.mp k).2))
  by_contra! n
  apply need a (highSub P.left i)
  intro x m y k
  exact mem_singleton.mpr ((mem_insert.mp (t _ m k)).resolve_right
    (fun d => n x m ((mem_singleton.mp d) ▸ (mem_anchors.mp k).2)))


/-- A four-clique end forces equality. Otherwise both ports must
meet every interior vertex of the end block. -/
theorem Trial.dichotomy (Z : Rim G U Q R A v a b) :
    (∀ g ∈ rejects G U Q f, g a = f b) ∨
    (∀ x ∈ A.erase v, G.Adj x a ∧ G.Adj x b) := by
  by_cases full : ∀ x ∈ A.erase v, G.Adj x a ∧ G.Adj x b
  · exact .inr full
  left
  push Not at full
  obtain ⟨x,m,d⟩ := full
  obtain ⟨⟨y,h,r⟩,z,k,s⟩ := Z.both
  intro g l
  obtain ⟨u,p,q⟩ := extColors (P.ink l) (P.uniform Z.block _ l _ h _ m)
    (mem_anchors.mpr ⟨highSub P.left Z.left,r⟩)
  obtain ⟨w,i,j⟩ := extColors (P.ink l) (P.uniform Z.block _ l _ k _ m)
    (mem_anchors.mpr ⟨highSub P.right Z.right,s⟩)
  have a1 := (mem_anchors.mp p).2
  have a2 := (mem_anchors.mp i).2
  have p1 := Z.cover _ m p
  have p2 := Z.cover _ m i
  simp only [mem_insert,mem_singleton] at p1 p2
  rcases p1 with rfl|rfl <;> rcases p2 with rfl|rfl <;>
    simp only [switch,ite_eq_left Z.left,ite_eq_right (P.toSpan.off Z.right)] at q j <;> grind

theorem Trial.full (Z : Rim G U Q R A v a b) (n : 3 ≤ #(rejects G U Q f)) :
    ∀ x ∈ A.erase v, G.Adj x a ∧ G.Adj x b :=
  (P.dichotomy Z).resolve_left fun t => by have := P.fiber Z.left _ t; omega

theorem Trial.regOfFull (Z : Rim G U Q R A v a b)
    (all : ∀ x ∈ A.erase v, G.Adj x a ∧ G.Adj x b) :
    ∀ x ∈ A, degIn G A x = 2 := by
  obtain ⟨x,m⟩ := Z.both.1
  have l := Z.block.subset (mem_erase.mp m.1).2
  obtain ⟨r,s⟩ := all x m.1
  have ha := mem_anchors.mpr ⟨highSub P.left Z.left,r⟩
  have hb := mem_anchors.mpr ⟨highSub P.right Z.right,s⟩
  have lo : 1 < degIn G (highs G) x := one_lt_card.mpr
    ⟨a,ha,b,hb,fun e => P.toSpan.off Z.right (e ▸ Z.left)⟩
  have e := P.deg l
  rw [Z.block.degIn_eq (mem_erase.mp m.1).2 (mem_erase.mp m.1).1] at e
  have := P.toSpan.small l
  intro y k
  rcases Z.block.clique_or_oddCycle P.tree.gallai with c|o
  · have := c.degIn_add_one (mem_erase.mp m.1).2
    have := c.degIn_add_one k
    omega
  exact o.2.2.2 _ k

theorem Trial.reg (Z : Rim G U Q R A v a b) (n : 3 ≤ #(rejects G U Q f)) :
    ∀ x ∈ A, degIn G A x = 2 := P.regOfFull Z (P.full Z n)

theorem Trial.avoid (Z : Rim G U Q R A v a b) (n : 3 ≤ #(rejects G U Q f))
    (l : g ∈ rejects G U Q f) : g a ≠ f b := by
  obtain ⟨x,m,_⟩ := Z.both.1
  have y := Z.block.subset (mem_erase.mp m).2
  obtain ⟨r,s⟩ := P.full Z n x m
  have ha := mem_anchors.mpr ⟨highSub P.left Z.left,r⟩
  have hb := mem_anchors.mpr ⟨highSub P.right Z.right,s⟩
  have bad := (mem_filter.mp l).2
  have inj := (available (f := switch Q f g) P.frame.cap P.mem y).2
    (le_of_not_gt fun h => bad (listCol_of_surplus P.tree.conn
      (fun _ i => (available P.frame.cap P.mem i).1) y h))
  intro eq
  have z := inj ha hb (by simp [switch,Z.left,P.toSpan.off Z.right,eq])
  exact P.toSpan.off Z.right (z ▸ Z.left)

end Reopen.Door.Clear.Tri.Signed
