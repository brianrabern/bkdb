import BK9.GallaiForest
import LowCount

/-! A Gallai tree of maximum degree four with fewer than eight
boundary edges either is complete or splits at a single bridge. -/
namespace Reopen.Door.Clear.LowEdge
open Finset SimpleGraph BK9 BK9.GallaiForest
open scoped Classical
variable {W : Type} [DecidableEq W] {L : SimpleGraph W} [DecidableRel L.Adj]
  {D U T : Finset W} {x y z : W}

def cost (L : SimpleGraph W) [DecidableRel L.Adj] (D : Finset W) :=
  ∑ x ∈ D, (4 - degIn L D x)

structure Bridge (L : SimpleGraph W) (D U T : Finset W) (x y : W) : Prop where
  join : U ∪ T = D
  dis : Disjoint U T
  left : x ∈ U
  right : y ∈ T
  adj : L.Adj x y
  only : ∀ u ∈ U, ∀ v ∈ T, L.Adj u v → u = x ∧ v = y

omit [DecidableRel L.Adj] in
theorem Bridge.rev (P : Bridge L D U T x y) : Bridge L D T U y x :=
  ⟨(union_comm ..).trans P.join,P.dis.symm,P.right,P.left,P.adj.symm,
    fun _ m _ n h => (P.only _ n _ m h.symm).symm⟩

omit [DecidableRel L.Adj] in
theorem Bridge.sub (P : Bridge L D U T x y) : U ⊂ D :=
  ⟨fun _ m => P.join ▸ mem_union_left _ m,
   fun h => disjoint_left.mp P.dis (h (P.join ▸ mem_union_right U P.right)) P.right⟩

omit [DecidableRel L.Adj] in
theorem Bridge.conn (P : Bridge L D U T x y) (C : ConnOn L D) : ConnOn L U := by
  apply connOn_of_root P.left
  intro z hz
  have R := C x (P.sub.1 P.left) z (P.sub.1 hz)
  suffices ∀ v, Reach L D x v → v ∈ U → Reach L U x v from this z R hz
  intro v h
  induction h with
  | refl => exact fun _ => .refl
  | @tail w v h a ih =>
    intro m
    have d := Reach.mem h (P.sub.1 P.left)
    rw [← P.join] at d
    rcases mem_union.mp d with l|r
    · exact (ih l).tail ⟨a.1,m⟩
    rw [(P.only v m w r a.1.symm).1]

theorem Bridge.deg (P : Bridge L D U T x y) {w} (m : w ∈ U) :
    degIn L D w = degIn L U w + if w = x then 1 else 0 := by
  rw [← P.join,degIn_union P.dis]
  by_cases eq : w = x
  · subst w
    have e : anchors L T x = {y} := by
      ext v; rw [mem_anchors,mem_singleton]
      exact ⟨fun h => (P.only _ m _ h.1 h.2).2, by rintro rfl; exact ⟨P.right,P.adj⟩⟩
    simp [degIn,e]
  have e : anchors L T w = ∅ := eq_empty_iff_forall_notMem.mpr fun v h =>
    eq (P.only _ m v (mem_anchors.mp h).1 (mem_anchors.mp h).2).1
  simp [degIn,eq,e]

theorem Bridge.sum (P : Bridge L D U T x y) (cap : ∀ v ∈ D, degIn L D v ≤ 4) :
    (∑ v ∈ U, (4 - degIn L D v)) + 1 = cost L U := by
  have e (v) (m : v ∈ U) :
      4 - degIn L D v + (if v = x then 1 else 0) = 4 - degIn L U v := by
    have := cap v (P.sub.1 m)
    have := P.deg m
    omega
  simpa [sum_add_distrib,P.left,cost] using sum_congr (s₁ := U) rfl e

theorem Bridge.costs (P : Bridge L D U T x y) (cap : ∀ v ∈ D, degIn L D v ≤ 4) :
    cost L D + 2 = cost L U + cost L T := by
  have e : cost L D = (∑ v ∈ U, (4 - degIn L D v)) + ∑ v ∈ T, (4 - degIn L D v) :=
    (congrArg (fun S => ∑ v ∈ S, (4 - degIn L D v)) P.join.symm).trans (sum_union P.dis)
  rw [← P.sum cap,← P.rev.sum cap]; omega

theorem endChoice (C : ConnOn L D) (N : ¬TwoConnOn L D) (G : GallaiOn L D)
    (cap : ∀ v ∈ D, degIn L D v ≤ 4) (E : EndBlock L D U x) :
    (∃ U T x y, Bridge L D U T x y) ∨
    4 ≤ ∑ v ∈ U.erase x, (4 - degIn L D v) := by
  have out : ∃ z ∈ D, z ∉ U := by
    by_contra! sub
    exact N ((Subset.antisymm E.subset sub) ▸ E.twoConn)
  obtain ⟨z,m,n⟩ := out
  obtain ⟨a,ma,b,mb,o,h⟩ := exists_crossing C E.subset ⟨x,E.mem⟩ m n
  have ax : a = x := Classical.byContradiction fun ne => o (E.closed _ ma ne b mb h)
  subst a
  have add : degIn L U x < degIn L D x := by
    apply card_lt_card
    refine ⟨filter_subset_filter _ E.subset,fun sub => o ?_⟩
    exact (mem_anchors.mp (sub (mem_anchors.mpr ⟨mb,h⟩))).1
  have dx := cap _ (E.subset E.mem)
  have le := E.two_le
  have middle (r : 3 ≤ #U) (reg : ∀ v ∈ U, degIn L U v = 2) :
      4 ≤ ∑ v ∈ U.erase x, (4 - degIn L D v) := by
    have eq : (∑ v ∈ U.erase x, (4 - degIn L D v)) = ∑ _v ∈ U.erase x, 2 :=
      sum_congr rfl fun _ m => by
        obtain ⟨d,k⟩ := mem_erase.mp m
        rw [E.degIn_eq k d,reg _ k]
    rw [eq,sum_const,smul_eq_mul,card_erase_of_mem E.mem]; omega
  rcases E.clique_or_oddCycle G with cl|cy
  · have sz := cl.degIn_add_one E.mem
    by_cases two : #U = 2
    · obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp two
      obtain ⟨w,wx,e⟩ : ∃ w, w ≠ x ∧ U = {w,x} := by
        have := E.mem
        rw [eq,mem_insert,mem_singleton] at this
        rcases this with rfl|rfl
        · exact ⟨v,ne.symm,eq.trans (pair_comm ..)⟩
        exact ⟨u,ne,eq⟩
      have mw : w ∈ U := by simp [e]
      have md := E.subset mw
      refine .inl ⟨{w},D.erase w,w,x,?_,by simp,by simp,mem_erase.mpr ⟨wx.symm,E.subset E.mem⟩,
        cl _ mw _ E.mem wx,?_⟩
      · simp [md]
      intro l ml r mr a
      obtain rfl := mem_singleton.mp ml
      have k := E.closed _ mw wx r (mem_erase.mp mr).2 a
      rw [e,mem_insert,mem_singleton] at k
      exact ⟨rfl,k.resolve_left (mem_erase.mp mr).1⟩
    by_cases three : #U = 3
    · exact .inr (middle three.ge fun v m => by have := cl.degIn_add_one m; omega)
    have unique : anchors L (D \ U) x = {b} := by
      have sm : U ∪ (D \ U) = D := union_sdiff_of_subset E.subset
      have plus := degIn_union (G := L) (show Disjoint U (D \ U) from disjoint_sdiff_self_right) x
      rw [sm] at plus
      exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_anchors.mpr
        ⟨mem_sdiff.mpr ⟨mb,o⟩,h⟩)) (by rw [card_singleton]; change degIn L (D \ U) x ≤ 1; omega) |>.symm
    refine .inl ⟨U,D \ U,x,b,union_sdiff_of_subset E.subset,disjoint_sdiff_self_right,E.mem,
      mem_sdiff.mpr ⟨mb,o⟩,h,?_⟩
    intro u mu v mv adj
    have ux : u = x := Classical.byContradiction fun d =>
      (mem_sdiff.mp mv).2 (E.closed u mu d v (mem_sdiff.mp mv).1 adj)
    subst u
    exact ⟨rfl,mem_singleton.mp (unique ▸ (mem_anchors.mpr ⟨mv,adj⟩ : v ∈ anchors L (D \ U) x))⟩
  exact .inr (middle cy.2.1 cy.2.2.2)

structure Tree (L : SimpleGraph W) [DecidableRel L.Adj] (D : Finset W) : Prop where
  ne : D.Nonempty
  conn : ConnOn L D
  gallai : GallaiOn L D
  cap : ∀ v ∈ D, degIn L D v ≤ 4
  cl : ∀ S ⊆ D, CliqueOn L S → #S ≤ 4

theorem Tree.left (K : Tree L D) (P : Bridge L D U T x y) : Tree L U :=
  ⟨⟨_,P.left⟩,P.conn K.conn,K.gallai.mono P.sub.1,
    fun v m => (degIn_mono P.sub.1 v).trans (K.cap _ (P.sub.1 m)),
    fun S h => K.cl S (h.trans P.sub.1)⟩

theorem Tree.split (K : Tree L D) (small : cost L D < 8) (nc : ¬CliqueOn L D) :
    ∃ U T x y, Bridge L D U T x y := by
  by_cases two : TwoConnOn L D
  · have cy := (K.gallai D Subset.rfl two).resolve_left nc
    have eq : cost L D = ∑ _v ∈ D, 2 :=
      sum_congr rfl fun v m => by rw [cy.2.2.2 _ m]
    rw [eq,sum_const,smul_eq_mul] at small
    have := cy.2.1
    apply (nc ?_).elim
    intro a ma b mb d
    have sub : anchors L D a ⊆ D.erase a :=
      fun u h => mem_erase.mpr ⟨(mem_anchors.mp h).2.ne.symm,(mem_anchors.mp h).1⟩
    have same := eq_of_subset_of_card_le sub (by
      rw [card_erase_of_mem ma]; change #D - 1 ≤ degIn L D a; rw [cy.2.2.2 _ ma]; omega)
    exact (mem_anchors.mp (same.symm ▸ (mem_erase.mpr ⟨d.symm,mb⟩ : b ∈ D.erase a) :
      b ∈ anchors L D a)).2
  obtain ⟨A,a,B,b,F,H,apart⟩ := exists_two_endBlocks K.conn two
  rcases endChoice K.conn two K.gallai K.cap F with p|l
  · exact p
  rcases endChoice K.conn two K.gallai K.cap H with p|r
  · exact p
  have sub := union_subset ((erase_subset a A).trans F.subset) ((erase_subset b B).trans H.subset)
  have big := sum_le_sum_of_subset (f := fun v => 4 - degIn L D v) sub
  have dis : Disjoint (A.erase a) (B.erase b) := disjoint_left.mpr fun v h m =>
    (apart _ (mem_erase.mp h).2 (mem_erase.mp h).1 _ (mem_erase.mp m).2 (mem_erase.mp m).1).1 rfl
  rw [sum_union dis] at big
  unfold cost at small
  omega

def SimpleEnd (L : SimpleGraph W) (D : Finset W) := CliqueOn L D ∧ (#D = 1 ∨ #D = 4)

theorem Tree.lower (K : Tree L D) :
    4 ≤ cost L D ∧ (cost L D < 6 → SimpleEnd L D) := by
  induction size : #D using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    by_cases small : cost L D < 6
    · by_cases cl : CliqueOn L D
      · have eq : cost L D = #D * (5 - #D) := by
          have same : cost L D = ∑ _v ∈ D, (5 - #D) :=
            sum_congr rfl fun v m => by have := cl.degIn_add_one m; omega
          rw [same,sum_const,smul_eq_mul]
        have lo := card_pos.mpr K.ne
        have hi := K.cl _ Subset.rfl cl
        have h : #D = 1 ∨ #D = 2 ∨ #D = 3 ∨ #D = 4 := by omega
        refine ⟨?_,fun _ => ⟨cl,?_⟩⟩ <;> rcases h with h|h|h|h <;> rw [h] at eq <;> omega
      obtain ⟨U,T,x,y,P⟩ := K.split (by omega) cl
      have a := (ih #U (by rw [← size]; exact card_lt_card P.sub) (K.left P) rfl).1
      have b := (ih #T (by rw [← size]; exact card_lt_card P.rev.sub) (K.left P.rev) rfl).1
      have := P.costs K.cap
      omega
    exact ⟨by omega,fun h => (small h).elim⟩

theorem Tree.bridge (K : Tree L D) (small : cost L D < 8) (nc : ¬CliqueOn L D) :
    ∃ U T x y, Bridge L D U T x y ∧ SimpleEnd L U ∧ SimpleEnd L T := by
  obtain ⟨U,T,x,y,P⟩ := K.split small nc
  obtain ⟨l,h⟩ := (K.left P).lower
  obtain ⟨r,k⟩ := (K.left P.rev).lower
  have := P.costs K.cap
  exact ⟨_,_,_,_,P,h (by omega),k (by omega)⟩

end Reopen.Door.Clear.LowEdge
