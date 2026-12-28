import TriRingEnds

/-! Cut off the two end blocks and count the edges of the middle. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

omit [Fintype V] in
theorem treeRest (K : Tree G U) (C : SplitAt G U A D v) : Tree G D :=
  ⟨⟨_,C.rev.mem⟩,C.rev.conn K.conn,K.gallai.mono C.rev.sub,
    fun x h => (degIn_mono C.rev.sub x).trans (K.cap _ (C.rev.sub h)),
    fun _ s => K.cl _ (s.trans C.rev.sub)⟩

omit [Fintype V] in
theorem endSize (P : EndBlock G U A v) (reg : ∀ x ∈ A, degIn G A x = 2) :
    3 ≤ #A ∧ 6 ≤ LowEdge.cost G A := by
  have sub : anchors G A v ⊆ A.erase v := fun _ h =>
    mem_erase.mpr ⟨(mem_anchors.mp h).2.ne.symm,(mem_anchors.mp h).1⟩
  have k := card_le_card sub
  rw [card_erase_of_mem P.mem] at k
  change degIn G A v ≤ _ at k
  rw [reg _ P.mem] at k
  have e : LowEdge.cost G A = ∑ _x ∈ A, 2 := sum_congr rfl fun x l => by rw [reg x l]
  rw [e,sum_const,smul_eq_mul]
  omega

variable (P : Trial G U Q R f)
include P

theorem Trial.sixBill : 7 ≤ LowEdge.cost G U := by
  by_contra! small
  have nc : ¬CliqueOn G U := by
    intro c
    apply P.notBlock
    refine ⟨P.tree.conn,fun v _ x m y h => ?_⟩
    by_cases d : x = y
    · subst y; exact .refl
    exact .tail .refl ⟨c x (mem_erase.mp m).2 y (mem_erase.mp h).2 d,h⟩
  obtain ⟨A,B,v,w,C,X,Y⟩ := P.tree.bridge (by omega) nc
  have endInfo {A B v w} (C : Bridge G U A B v w) (X : SimpleEnd G A) :
      ∃ a ∈ Q, ∃ b ∈ R, (∀ g ∈ rejects G U Q f, g a = f b) ∧
        ∀ x ∈ A, anchors G (highs G) x ⊆ {a,b} := by
    have l := C.sub.1 C.left
    have sz : #A = 4 := X.2.resolve_left fun h => by
      have d := P.deg l
      have e := C.deg C.left
      rw [ite_eq_left rfl] at e
      have := X.1.degIn_add_one C.left
      have := P.toSpan.small l
      omega
    have block : EndBlock G U A v := by
      refine ⟨C.sub.1,by omega,⟨C.conn P.tree.conn,?_⟩,C.left,?_⟩
      · intro i _ x m y h
        by_cases d : x = y
        · subst y; exact .refl
        exact .tail .refl ⟨X.1 x (mem_erase.mp m).2 y (mem_erase.mp h).2 d,h⟩
      intro x m d y h e
      rw [← C.join] at h
      exact (mem_union.mp h).resolve_right fun t => d (C.only x m y t e).1
    obtain ⟨a,b,Z⟩ := P.rim block
    refine ⟨a,Z.left,b,Z.right,(P.dichotomy Z).resolve_right ?_,?_⟩
    · intro full
      obtain ⟨x,m,_⟩ := Z.both.1
      obtain ⟨r,s⟩ := full x m
      obtain ⟨d,i⟩ := mem_erase.mp m
      have low : 1 < degIn G (highs G) x := one_lt_card.mpr
        ⟨a,mem_anchors.mpr ⟨highSub P.left Z.left,r⟩,b,mem_anchors.mpr ⟨highSub P.right Z.right,s⟩,
          fun e => P.toSpan.off Z.right (e ▸ Z.left)⟩
      have := P.deg (C.sub.1 i)
      have := X.1.degIn_add_one i
      have := block.degIn_eq i d
      omega
    intro x m
    by_cases d : x = v
    · subst x
      have k := C.deg C.left
      rw [ite_eq_left rfl] at k
      have := P.deg l
      have := X.1.degIn_add_one C.left
      have z : degIn G (highs G) v = 0 := by omega
      rw [card_eq_zero.mp z]
      exact empty_subset _
    exact Z.cover _ (mem_erase.mpr ⟨d,m⟩)
  obtain ⟨a,i,b,j,t,z⟩ := endInfo C X
  obtain ⟨c,k,d,l,s,y⟩ := endInfo C.rev Y
  obtain ⟨rfl,rfl⟩ := P.reach i j t k l s
  apply P.noPair i j
  intro x m
  rw [← C.join] at m
  exact (mem_union.mp m).elim (z x) (y x)


theorem Trial.middle (n : 3 ≤ #(rejects G U Q f))
    (X : EndBlock G U A v) (Y : EndBlock G U B w)
    (sep : ∀ x ∈ A, x ≠ v → ∀ y ∈ B, y ≠ w → x ≠ y ∧ ¬ G.Adj x y) :
    10 ≤ LowEdge.cost G U := by
  obtain ⟨a,b,L⟩ := P.rim X
  obtain ⟨c,d,M⟩ := P.rim Y
  have r := P.reg L n
  have t := P.reg M n
  let D := U \ A.erase v
  have s : B ⊆ D := by
    intro y l
    refine mem_sdiff.mpr ⟨Y.subset l,fun h => ?_⟩
    obtain ⟨u,m⟩ := mem_erase.mp h
    by_cases e : y = w
    · subst y
      obtain ⟨z,k,o⟩ := degIn_pos_iff.mp (show 0 < degIn G B w by rw [t _ l]; decide)
      exact (sep w m u z k o.ne.symm).2 o
    exact (sep y m u y l e).1 rfl
  have Z : EndBlock G D B w :=
    ⟨s,Y.two_le,Y.twoConn,Y.mem,fun x l u y h => Y.closed x l u y (mem_sdiff.mp h).1⟩
  have cut := cutEnd X
  have W := treeRest P.tree cut
  have J := treeRest W (cutEnd Z)
  have diff : v ≠ w := by
    rintro rfl
    obtain ⟨g,l⟩ := P.spare
    have u (x) (_m : x ∈ U) : 3 ∈ lists G (switch Q f g) x := by
      refine mem_sdiff.mpr ⟨mem_range.mpr (by decide),?_⟩
      intro h
      obtain ⟨y,i,e⟩ := mem_image.mp h
      obtain ⟨T,k,V⟩ := P.frame.cov _ (mem_filter.mp (mem_anchors.mp i).1).2
      obtain ⟨p,q,j⟩ := P.fits.change P.left (mem_filter.mp l).1 T V
      exact ((shape V.size q).1 _ k).ne ((j _ k).symm.trans e)
    have sz := fun x m => (available (f := switch Q f g) P.frame.cap P.mem (x := x) m).1
    have bad := (mem_filter.mp l).2
    obtain ⟨x,h,_⟩ := L.both.1
    obtain ⟨y,k,_⟩ := M.both.1
    have i := u _ (X.subset (mem_erase.mp h).2)
    have j := u _ (Y.subset (mem_erase.mp k).2)
    rw [endLists X P.tree.conn sz bad x h] at i
    rw [endLists Y P.tree.conn sz bad y k] at j
    have inc : blocked G B (lists G (switch Q f g)) v ⊆
        blocked G D (lists G (switch Q f g)) v := by
      intro color h
      obtain ⟨o,bad⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨o,?_⟩
      rintro ⟨p,q,z⟩
      exact bad ⟨p,fun _ m => q _ (s m),fun _ m _ h => z _ (s m) _ (s h)⟩
    exact Finset.disjoint_left.mp (exactSplit cut P.tree.conn sz bad).1 i (inc j)
  let E := D \ B.erase w
  have ve : v ∈ E := by
    refine mem_sdiff.mpr ⟨cut.rev.mem,fun m => ?_⟩
    obtain ⟨x,h,e⟩ := degIn_pos_iff.mp (show 0 < degIn G A v by rw [r _ X.mem]; decide)
    exact (sep x h e.ne.symm v (mem_erase.mp m).2 diff).2 e.symm
  have we : w ∈ E := (cutEnd Z).rev.mem
  have mid : 6 ≤ LowEdge.cost G E := by
    by_contra! small
    obtain ⟨cl,one|four⟩ := J.lower.2 small
    · exact diff (card_le_one.mp one.le _ ve _ we)
    have eq := (cutEnd Z).deg
    have h := W.cap w (Z.subset Z.mem)
    change degIn G D w ≤ 4 at h
    have k := cl.degIn_add_one we
    change degIn G E w + 1 = #E at k
    change #E = 4 at four
    change degIn G B w + degIn G E w = degIn G D w at eq
    rw [t _ Z.mem] at eq
    omega
  have one := cut.bill (P.tree.cap _ (X.subset X.mem))
  have two := (cutEnd Z).bill (W.cap _ (Z.subset Z.mem))
  change LowEdge.cost G A + LowEdge.cost G D = _ at one
  change LowEdge.cost G B + LowEdge.cost G E = LowEdge.cost G D + 4 at two
  have := (endSize X r).2
  have := (endSize Z t).2
  omega


theorem Trial.distinct (n : 3 ≤ #(rejects G U Q f))
    (X : EndBlock G U A v) (Y : EndBlock G U B w)
    (sep : ∀ x ∈ A, x ≠ v → ∀ y ∈ B, y ≠ w → x ≠ y ∧ ¬ G.Adj x y)
    {a b c d : V} (L : Rim G U Q R A v a b) (M : Rim G U Q R B w c d) : a ≠ c := by
  rintro rfl
  have dis : Disjoint (A.erase v) (B.erase w) :=
    Finset.disjoint_left.mpr fun x m l =>
      (sep _ (mem_erase.mp m).2 (mem_erase.mp m).1 _ (mem_erase.mp l).2 (mem_erase.mp l).1).1 rfl
  have s : A.erase v ∪ B.erase w ⊆ G.neighborFinset a \ Q := by
    intro x l
    rw [mem_sdiff,mem_neighborFinset]
    rcases mem_union.mp l with m|m
    · exact ⟨(P.full L n _ m).1.symm,fun j =>
        pieceLow P.mem (X.subset (mem_erase.mp m).2) (highSub P.left j)⟩
    exact ⟨(P.full M n _ m).1.symm,fun j =>
      pieceLow P.mem (Y.subset (mem_erase.mp m).2) (highSub P.left j)⟩
  have k := card_le_card s
  rw [card_union_of_disjoint dis,card_erase_of_mem X.mem,card_erase_of_mem Y.mem,
    P.left.outside L.left] at k
  have := (endSize X (P.reg L n)).1
  have := (endSize Y (P.reg M n)).1
  omega

theorem Trial.maxThree (n : 3 ≤ #(rejects G U Q f))
    (X : EndBlock G U A v) (Y : EndBlock G U B w)
    (sep : ∀ x ∈ A, x ≠ v → ∀ y ∈ B, y ≠ w → x ≠ y ∧ ¬ G.Adj x y) :
    #(rejects G U Q f) ≤ 3 := by
  obtain ⟨a,b,L⟩ := P.rim X
  obtain ⟨c,d,M⟩ := P.rim Y
  have ac := P.distinct n X Y sep L M
  obtain ⟨p,t,e⟩ := P.fits R P.right
  have inRange (x) (h : x ∈ R) : f x ∈ range 3 :=
    mem_range.mpr (by rw [e _ h]; exact (shape P.right.size t).1 _ h)
  obtain ⟨z,m,l⟩ := exists_mem_notMem_of_card_lt_card
    (show #({f b,f d} : Finset ℕ) < #(range 3) by
      rw [card_range]; have := card_insert_le (f b) {f d}; rw [card_singleton] at this; omega)
  simp only [mem_insert,mem_singleton,not_or] at l
  let F := fun g : V → ℕ => (g a,g c)
  let J := (range 3).erase (f b) ×ˢ (range 3).erase (f d)
  have mem : (z,z) ∈ J := mem_product.mpr ⟨mem_erase.mpr ⟨l.1,m⟩,mem_erase.mpr ⟨l.2,m⟩⟩
  have inj : Set.InjOn F ↑(rejects G U Q f) :=
    fun _ h _ k r => determine P.left.size (mem_filter.mp h).1 (mem_filter.mp k).1
      L.left M.left ac (congrArg Prod.fst r) (congrArg Prod.snd r)
  have sub : (rejects G U Q f).image F ⊆ J.erase (z,z) := by
    intro u k
    obtain ⟨g,h,rfl⟩ := mem_image.mp k
    have r := shape P.left.size (mem_filter.mp h).1
    refine mem_erase.mpr ⟨fun eq => ac (r.2.1 L.left M.left ?_),mem_product.mpr
      ⟨mem_erase.mpr ⟨P.avoid L n h,mem_range.mpr (r.1 _ L.left)⟩,
       mem_erase.mpr ⟨P.avoid M n h,mem_range.mpr (r.1 _ M.left)⟩⟩⟩
    exact (congrArg Prod.fst eq).trans (congrArg Prod.snd eq).symm
  have k := card_le_card sub
  rw [card_image_iff.mpr inj,card_erase_of_mem mem] at k
  unfold J at k
  rw [card_product,card_erase_of_mem (inRange _ L.right),
    card_erase_of_mem (inRange _ M.right),card_range] at k
  exact k

omit P in
theorem strictBill (H : Span G U Q R) (F : Fits G six f) (n : (rejects G U Q f).Nonempty) :
    3 * #(rejects G U Q f) < ∑ x ∈ U, degIn G (highs G) x := by
  obtain ⟨g,m⟩ := n
  obtain ⟨T,d⟩ := blockedTree H.frame H.mem (mem_filter.mp m).2
  have sum : (∑ x ∈ U, degIn G (highs G) x) = LowEdge.cost G U :=
    sum_congr rfl fun x l => by have := d _ l; omega
  rw [sum]
  have := T.lower.1
  by_cases h : 2 ≤ #(rejects G U Q f)
  · have P : Trial G U Q R f := ⟨H,F,h⟩
    have k := P.sixBill
    by_cases t : 3 ≤ #(rejects G U Q f)
    · obtain ⟨_,_,_,_,X,Y,s⟩ := exists_two_endBlocks T.conn P.notBlock
      have := P.maxThree t X Y s
      have := P.middle t X Y s
      omega
    omega
  omega

end Reopen.Door.Clear.Tri.Signed
