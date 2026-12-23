import OpenNine

/-! # How a tip could fail to have an unheld exchange -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (rx : Release G (s b) x)
    (mob : P.mobile G s b x)
include m sel cur rx mob
local notation "opp" => anchors G (s (!b)) x
local notation "row" => P.rows G r (P.splitSix G r)
local notation "site" => (b,carrier G opp)

theorem seat_trial (hw : w ∈ (row).inside s site) (free : (w,!b) ∉ K) : P.Trial G r K s b x w := by
  have hit := ((candidates _ m sel.best cur.1.1 mob rx).mp hw).1
  have stay := (free_room m sel.best sel.backed cur.1 rx mob.1).2 w hw
  have no := System.unheld sel.rules m.degree_le cur sel.separated.realized.1 rx
  refine ⟨cur,rx,.inl mob.1,hit,stay,?_⟩
  intro v c h
  by_cases e : c = b
  · subst c
    simp only [exchange,↓reduceIte]
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => no (e ▸ h),cur.2 _ _ h⟩)
  have other : c = !b := Bool.eq_not_of_ne e
  subst c
  simp only [exchange,ite_eq_right e]
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => free (e ▸ h),cur.2 _ _ h⟩)

theorem seat_of_allowed (hw : w ∈ opp) (ok : Free G (insert w ((s b).erase x)))
    (perm : Permitted G (insert x opp) w) : w ∈ (row).inside s site := by
  have cx : Completes G opp x := fun _ h => (mem_anchors.mp h).2
  apply (candidates _ m sel.best cur.1.1 mob rx).mpr
  refine ⟨hw,(trial_iff m sel.best sel.backed cur.1.1 mob rx hw).mp ⟨hw,ok,perm,?_⟩⟩
  rw [unchanged (rx.face m cur.1.1.1) cx perm (recorded m cur.1.1 mob rx).2]
  exact mob.2.1

/-- With just one code, failure forces equality on both sides of the count. -/
theorem full_seats (size : (carrier G opp).card ≠ 6)
    (stuck : ¬ ∃ w, P.Trial G r K s b x w) :
    7 ≤ (carrier G opp).card ∧
    (row).outside s site = carrier G opp \ opp ∧
    ((row).inside s site).card ≤ (carrier G opp).card - 4 ∧
    G.IsNClique (carrier G opp).card (carrier G opp) := by
  classical
  let O := (row).outside s site
  let I := (row).inside s site
  have src : x ∈ O := source _ m sel.best cur.1.1 mob rx
  have all (w) (hw : w ∈ I) : (w,!b) ∈ K :=
    by_contra fun no => stuck ⟨_,seat_trial m sel cur rx mob hw no⟩
  have empty : (I.filter fun w => (w,!b) ∉ K) = ∅ :=
    eq_empty_of_forall_notMem fun _ h => (mem_filter.mp h).2 (all _ (mem_filter.mp h).1)
  have count := supply (index := (row).index) (b := b) (s := s) (R := I) (S := {x})
    (D := codes site) (fun _ h => (mem_filter.mp h).2) (singleton_subset_iff.mpr src)
    (fun _ h => ⟨cur.2 _ _ h,fun k => System.unheld sel.rules m.degree_le cur
      sel.separated.realized.1 rx ((mem_singleton.mp k) ▸ h)⟩) sel.separated.balanced
  have one : (codes site).card = 1 := by simp [codes,size]
  rw [empty,card_empty,one,card_singleton] at count
  have le : I.card ≤ O.card := by
    change I.card + 1 ≤ 0 + O.card + 1 at count
    omega
  have big : 7 ≤ (carrier G opp).card := by
    by_contra! small
    exact Nat.not_succ_le_self _ ((small_supply m sel.best sel.backed cur.1 rx mob (by omega)).trans le)
  obtain ⟨a,c⟩ := large_count (P.splitSix G r) m sel.best sel.backed cur.1.1 mob rx big
  have q := rx.face m cur.1.1.1
  have eq : O = carrier G opp \ opp := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨vs,_,name⟩ := (mem_pool _ _).mp hv
      exact mem_sdiff.mpr ⟨(name_spec name).2,fun h =>
        Finset.disjoint_left.mp (cur.1.1.1 b).1.disj vs (mem_anchors.mp h).1⟩
    rw [card_sdiff_of_subset (contained ..),q.four.card_eq]
    exact c.trans le
  refine ⟨big,eq,le.trans a,?_,rfl⟩
  intro v hv u hu ne
  by_cases vq : v ∈ opp
  · exact q.sees vq hu ne.symm
  obtain ⟨_,pl,n⟩ := (mem_pool (P.splitSix G r) (s b)).mp (eq.ge (mem_sdiff.mpr ⟨hv,vq⟩))
  obtain ⟨_,_,name,see,_⟩ := pl
  rw [n] at name
  exact see _ ((Prod.mk.inj (Option.some.inj name)).2.symm ▸ hu) ne.symm

end ThreeEdges.Support.Policy
