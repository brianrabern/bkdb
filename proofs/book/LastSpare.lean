import SpareBarrier
import FollowRow
import Qualification

/-! # The last departure separates the spares

Follow the row even through moves not using the original pool.
If a fixed contact misses two members of the original row of size at
least three, a parked name touching it blocks its entire component.
-/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {x y z w q : V} {C T D U : Finset V} {K : Holds V}
    {F : SimpleGraph V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (a : P.Domain G r K b D U s)
    (many : 3 ≤ (U ∩ s b).card)
    (hx : x ∈ U ∩ s b) (hy : y ∈ U ∩ s b) (ne : x ≠ y)
include m sel a many hx hy ne

/-- Four universal members seeing z give a seven-clique, and z
cannot have four or five neighbours in a seven. -/
theorem Domain.no_four_contacts (xz : ¬ G.Adj x z) (yz : ¬ G.Adj y z)
    (touch : ∀ i ∈ T, i ∈ D ∧ G.Adj z i ∧ ∀ j ∈ D, j ≠ i → G.Adj i j) :
    T.card ≤ 3 := by
  by_contra! n
  have xt := (a.support sel m (mem_inter.mp hx).1)
  have yt := (a.support sel m (mem_inter.mp hy).1)
  have far : z ∉ D := fun k => xz (xt.2.1 z k (by rintro rfl; exact yz (yt.2.1 _ k ne)))
  have upper : (insert z D).card ≤ 8 := by
    refine BK9.F.Parts.small m (show T ⊆ insert z D from fun i h =>
      mem_insert_of_mem (touch i h).1) n.le ?_
    intro i h j k diff
    rcases mem_insert.mp k with rfl|p
    · exact (touch i h).2.1.symm
    exact (touch i h).2.2 j p diff
  rw [card_insert_of_notMem far] at upper
  let H := anchors G (s (!b)) x
  have hs : H ⊆ D := by rw [xt.2.2 (mem_inter.mp hx).2]; exact contained G H
  have face := (a.release x (mem_inter.mp hx).1 (mem_inter.mp hx).2).face m a.cur.1.1.1
  have dis := (a.cur.1.1.1 b).1.disj.mono (inter_subset_right (s₁ := U)) face.sub
  have size : 7 ≤ ((U ∩ s b) ∪ H).card := by
    rw [card_union_of_disjoint dis,show H.card = 4 from face.four.card_eq]
    omega
  have sub : (U ∩ s b) ∪ H ⊆ D :=
    union_subset (fun _ h => (a.support sel m (mem_inter.mp h).1).1) hs
  have eq := eq_of_subset_of_card_le sub (by omega)
  have cl : CliqueOn G D := by
    intro i hi j hj ij
    rcases mem_union.mp (eq.ge hi) with k|k
    · exact (a.support sel m (mem_inter.mp k).1).2.1 _ hj ij.symm
    rcases mem_union.mp (eq.ge hj) with l|l
    · exact ((a.support sel m (mem_inter.mp l).1).2.1 _ hi ij).symm
    exact face.four.isClique k l ij
  have off : Disjoint ({x,y} : Finset V) (anchors G D z) := by
    apply Finset.disjoint_left.mpr
    intro i hi h
    have e := (mem_anchors.mp h).2.symm
    rcases mem_insert.mp hi with rfl|k
    · exact xz e
    exact yz ((mem_singleton.mp k) ▸ e)
  have c := card_le_card (union_subset (insert_subset xt.1 (singleton_subset_iff.mpr yt.1))
    (show anchors G D z ⊆ D from filter_subset ..))
  rw [card_union_of_disjoint off,card_pair ne] at c
  have cap := Tips.at_most_three m (p := z) (by unfold degIn; omega)
    (size.trans (card_le_card sub)) cl
  exact n.not_ge ((card_le_card (show T ⊆ anchors G D z from fun _ h =>
    mem_anchors.mpr ⟨(touch _ h).1,(touch _ h).2.1⟩)).trans cap)

variable (sink : Sink (P.Move G r K b) s)
include sink

theorem Domain.parked_component (qu : q ∈ U)
    (visit : ∃ u, ReflTransGen (P.Move G r K b) s u ∧ q ∈ u b)
    (fc : C ⊆ fixed G s b) (conn : ConnOn G C) (zc : z ∈ C)
    (qz : G.Adj q z) (xz : ¬ G.Adj x z) (yz : ¬ G.Adj y z)
    (path : ReflTransGen (P.Move G r K b) s t)
    (out : q ∉ t b) (f : Witness G (t b) F T) : Disjoint C T := by
  classical
  obtain ⟨R,ur,d,num⟩ := a.follow m sel path
  have miss : ∃ i ∈ R ∩ t b, ¬ G.Adj i z := by
    by_contra! all
    have size := a.no_four_contacts m sel many hx hy ne xz yz (T := insert q (R ∩ t b)) (by
      intro i h
      have ir : i ∈ R := (mem_insert.mp h).elim (fun e => e.symm ▸ ur qu)
        (fun k => (mem_inter.mp k).1)
      have u := d.support sel m ir
      exact ⟨u.1,((mem_insert.mp h).elim (fun e => e.symm ▸ qz)
        (fun k => all i k)).symm,u.2.1⟩)
    rw [card_insert_of_notMem (fun h => out (mem_inter.mp h).2)] at size
    omega
  obtain ⟨i,ih,iz⟩ := miss
  have guard : Guarded G C {i} {q} := by
    intro Z sub pos
    by_cases zz : z ∈ Z
    · exact ⟨z,zz,.inl ⟨⟨q,by simp,qz⟩,i,by simp,iz⟩⟩
    by_contra! no
    have cl : Closed G C Z := by
      intro l hl k kc e
      by_contra ko
      exact (no l hl).2 k (mem_sdiff.mpr ⟨kc,ko⟩) e
    obtain ⟨l,hl⟩ := pos
    exact zz (conn_in_closed conn le_rfl Subset.rfl cl
      (not_disjoint_iff.mpr ⟨l,hl,sub hl⟩) zc)
  exact ((d.along m sel (sink _ path)).barrier m sel sink path f
    (singleton_subset_iff.mpr (mem_inter.mp ih).1) (singleton_subset_iff.mpr (ur qu))
    (by simpa using visit) guard fc (singleton_subset_iff.mpr (mem_inter.mp ih).2)
    (disjoint_singleton_left.mpr out)).1


/-- A departure of w needs q present. The witness has to contain
a fixed neighbour of w that is forbidden while q is across. -/
def Needs (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (b : Bool) (s : Sides V) (w q : V) :=
  w ≠ q ∧ ∃ z ∈ fixed G s b, G.Adj w z ∧
    ∀ t, ReflTransGen (P.Move G r K b) s t → q ∉ t b →
      ∀ F T, Witness G (t b) F T → z ∉ T

omit a many hx hy ne in
/-- Every nonempty family of absent visitors has a member with no
dependency inside the family. The rows need not be the same. -/
theorem last_departure {Q : Finset V} (away : Disjoint Q (s b))
    (visit : ∃ p, ReflTransGen (P.Move G r K b) s p ∧ ¬ Disjoint Q (p b)) :
    ∃ i ∈ Q, ∀ q ∈ Q, ¬ P.Needs G r K b s i q := by
  classical
  obtain ⟨p,reach,hit⟩ := visit
  by_contra! cycle
  suffices keep : ∀ u, ReflTransGen (P.Move G r K b) p u → ¬ Disjoint Q (u b) from
    keep s (sink p reach) away
  intro u path
  induction path with
  | refl => exact hit
  | @tail l k before step ih =>
    have prev := reach.trans before
    obtain ⟨I,dec,A,i,j,d,rfl,_⟩ := step
    intro gone
    have lost (v) (vq : v ∈ Q) (vl : v ∈ l b) : v = i := by
      by_contra n
      exact Finset.disjoint_left.mp gone vq (by simp [exchange,n,vl])
    obtain ⟨v,vq,vl⟩ := not_disjoint_iff.mp ih
    have iq : i ∈ Q := lost v vq vl ▸ vq
    obtain ⟨q,hq,ne,z,zf,iz,no⟩ := cycle i iq
    have out : q ∉ l b := fun h => ne (lost q hq h).symm
    have zl := (mem_filter.mp ((fixed_eq m sel sink prev).ge zf)).1
    exact no l prev out I A d.witness (d.all_contacts m zl iz).1

omit a many hx hy ne in
/-- Mutual dependency applies across rows and even across different
witnesses at the starting position. -/
theorem cannot_park_both (need : P.Needs G r K b s w q) (back : P.Needs G r K b s q w)
    (visit : ∃ p, ReflTransGen (P.Move G r K b) s p ∧ q ∈ p b)
    (qo : q ∉ s b) (wo : w ∉ s b) : False := by
  obtain ⟨p,reach,h⟩ := visit
  have away : Disjoint ({w,q} : Finset V) (s b) := by simp [wo,qo]
  obtain ⟨i,ih,free⟩ := last_departure m sel sink away
    ⟨p,reach,not_disjoint_iff.mpr ⟨q,by simp,h⟩⟩
  simp only [mem_insert,mem_singleton] at ih
  rcases ih with rfl|rfl
  · exact free _ (by simp) need
  exact free _ (by simp) back

/-- A test in the initial position for a directed dependency. There
is no condition on the row of w or on whether w can move now. -/
theorem Domain.needs_of_path {z' : V} (qu : q ∈ U) (diff : w ≠ q)
    (visit : ∃ u, ReflTransGen (P.Move G r K b) s u ∧ q ∈ u b)
    (fc : C ⊆ fixed G s b) (conn : ConnOn G C) (zc : z ∈ C) (zc' : z' ∈ C)
    (qz : G.Adj q z) (xz : ¬ G.Adj x z) (yz : ¬ G.Adj y z)
    (wz : G.Adj w z') : P.Needs G r K b s w q := by
  refine ⟨diff,z',fc zc',wz,?_⟩
  intro t path away I A f
  exact Finset.disjoint_left.mp
    (a.parked_component m sel many hx hy ne sink qu visit fc conn zc qz xz yz path away f) zc'

/-- Two names which can each visit this side cannot both finish
across if their fixed contacts with two misses are connected. -/
theorem Domain.last_spare {z' : V} (qu : q ∈ U) (wu : w ∈ U) (diff : q ≠ w)
    (visit : ∃ u, ReflTransGen (P.Move G r K b) s u ∧ q ∈ u b)
    (other : ∃ u, ReflTransGen (P.Move G r K b) s u ∧ w ∈ u b)
    (fc : C ⊆ fixed G s b) (conn : ConnOn G C) (zc : z ∈ C) (zc' : z' ∈ C)
    (qz : G.Adj q z) (xz : ¬ G.Adj x z) (yz : ¬ G.Adj y z)
    (wz : G.Adj w z') (xz' : ¬ G.Adj x z') (yz' : ¬ G.Adj y z')
    (qo : q ∉ s b) (wo : w ∉ s b) : False := by
  exact cannot_park_both m sel sink
    (a.needs_of_path m sel many hx hy ne sink qu diff.symm visit fc conn zc zc' qz xz yz wz)
    (a.needs_of_path m sel many hx hy ne sink wu diff other fc conn zc' zc wz xz' yz' qz)
    visit qo wo

/-- The exterior regions of different spares at a pair of highs
are separated in the fixed graph of the entire side. -/
theorem Domain.separate_exterior {J : SimpleGraph V} [DecidableRel J.Adj]
    {W Q : Finset V} {z' : V} (j : Witness G (s b) J W)
    (xw : x ∈ W) (hi : 5 ≤ degIn J W x) (safe : (¬ Detachable J W x) ∨ W.card = 9)
    (yw : y ∈ W) (high : 5 ≤ degIn J W y) (pool : Q ⊆ U) (away : Q ⊆ s (!b))
    (qs : q ∈ Q) (ws : w ∈ Q) (fc : C ⊆ fixed G s b) (conn : ConnOn G C)
    (zc : z ∈ C) (zc' : z' ∈ C) (out : z ∉ W) (out' : z' ∉ W)
    (qz : G.Adj q z) (wz : G.Adj w z') : q = w := by
  classical
  have xy := a.adjacent sel (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne
  have ry := a.release _ (mem_inter.mp hy).1 (mem_inter.mp hy).2
  have far (i) (h : i ∈ Q) := Finset.disjoint_right.mp (a.cur.1.1.1 b).1.disj (away h)
  have visit (i) (h : i ∈ Q) : ∃ u, ReflTransGen (P.Move G r K b) s u ∧ i ∈ u b :=
    ⟨_,.single (a.exchange_high m sel (mem_inter.mp hx).1 (pool h) (away h) j xw hi
      ⟨y,ry,xy⟩ safe),by simp [exchange]⟩
  have miss {i k} (iw : i ∈ W) (level : 5 ≤ degIn J W i) (kc : k ∈ C) (ko : k ∉ W) :
      ¬ G.Adj i k := by
    have all := (j.saturated (a.cur.1.1.1 b).1 (m.degree_le _) iw level).2.2.1
    exact fun e => ko (mem_anchors.mp (all.ge (mem_anchors.mpr ⟨(mem_filter.mp (fc kc)).1,e⟩))).1
  by_contra diff
  exact a.last_spare m sel many hx hy ne sink (pool qs) (pool ws) diff (visit _ qs) (visit _ ws)
    fc conn zc zc' qz (miss xw hi zc out) (miss yw high zc out) wz
    (miss xw hi zc' out') (miss yw high zc' out') (far _ qs) (far _ ws)

#print axioms last_departure
#print axioms Domain.needs_of_path
#print axioms Domain.parked_component
#print axioms Domain.separate_exterior
end ThreeEdges.Support.Policy
