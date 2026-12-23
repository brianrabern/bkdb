import VacancyRows

/-! # A shared class that imports more than it exports has room to fill -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {s t u r : Sides V} {b : Bool} {x y z : V}
    {D : Finset V} {K : Key V}

noncomputable def shared (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (x : V) : Finset V := by
  classical
  exact (P.holesAt G s x).filter (P.Shared G s)

@[simp] theorem mem_shared : y ∈ P.shared G s x ↔ y ∈ P.holesAt G s x ∧ P.Shared G s y := by
  classical
  simp [shared]

noncomputable def piece (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (x : V) (b : Bool) (K : Key V) :=
  (P.shared G s x).filter fun v => P.key G s b v = K

theorem mem_piece : y ∈ P.piece G s x b K ↔ y ∈ P.group G s x b K ∧ P.Shared G s y := by
  simp [piece,group,and_right_comm]

omit [DecidableRel G.Adj] in
theorem key_open (k : P.key G s b y = K) (dk : D ∈ K) (no : ¬ P.Shared G s y) :
    P.key G s (!b) y = ∅ := by
  by_contra ne
  apply no
  intro i
  by_cases e : i = b
  · rw [e,k]; exact ne_empty_iff_nonempty.mpr ⟨_,dk⟩
  rw [Bool.eq_not_of_ne e]
  exact ne

variable (m : Reverse.Minimum G) (p : P.Peak G s)

/-- Reserve one further partner at a fully permitted five. -/
noncomputable def extra (G : SimpleGraph V) (i : Bool × Finset V) : ℕ := by
  classical
  exact if i.2.card = 5 ∧ ∀ v ∈ i.2, Permitted G i.2 v then 1 else 0

omit [DecidableRel G.Adj] in
theorem extra_spec (i : Bool × Finset V) :
    extra G i = 0 ∨ (extra G i = 1 ∧ i.2.card = 5 ∧ ∀ v ∈ i.2, Permitted G i.2 v) := by
  unfold extra
  split <;> simp_all

include m p in
theorem open_count (w : P.Walk G s x t y) (k : P.key G s b y = K) (dk : D ∈ K)
    (op : P.key G s (!b) y = ∅) :
    3 + extra G (!b,D) ≤ (P.group G s x b K ∩ s b).card ∧
    ((P.piece G s x b K).Nonempty → (core G D).card = 6 →
      4 ≤ (P.group G s x b K ∩ s b).card) := by
  obtain ⟨f,eq,q⟩ := w.face k dk
  let F := insert y (D ∩ t b)
  have sub : F ⊆ insert y (t b) := insert_subset_insert _ inter_subset_right
  have all : ∀ v ∈ F.erase y, Permitted G F v → Turn G (t b) y v := by
    rcases turns m w.gap sub q with a | ⟨_,_,_,tight,_⟩
    · exact a
    exact ((w.free p (!b)).mpr op _ (insert_subset_insert _ (filter_subset ..))
      ((tight.four m).insert fun _ h => (mem_anchors.mp h).2)).elim
  rw [← w.count]
  constructor
  · rcases extra_spec (G := G) (!b,D) with h | ⟨h,size,perm⟩
    · rw [h]
      exact three_of_five m q (mem_insert_self ..)
        (fun _ a ok => Walk.moves m p w k (all _ a ok))
    have id : F = D := eq_of_subset_of_card_le
      (insert_subset (mem_core.mp (group_sub m p dk (w.live k))).1 inter_subset_left)
      (size.le.trans q.card_eq.ge)
    rw [h]
    apply f.four.card_eq.ge.trans
    apply card_le_card
    intro v hv
    have hit : v ∈ F := mem_insert_of_mem hv
    have ne : v ≠ y := fun r => w.gap.out _ (r ▸ (mem_inter.mp hv).2)
    apply Walk.moves m p w k (all v (mem_erase.mpr ⟨ne,hit⟩) ?_)
    rw [id] at hit ⊢
    exact perm _ hit
  rintro ⟨z,zp⟩ size
  obtain ⟨zg,zs⟩ := mem_piece.mp zp
  obtain ⟨l,zk⟩ := mem_filter.mp zg
  obtain ⟨_,wz⟩ := mem_holesAt.mp l
  have perm := (shared_bound m p wz (zk.symm ▸ dk : D ∈ P.key G s b z) (zs (!b))).2 size
  have a := transfer_record (w.start_gap.prim _).left w.eq.symm
    (mem_key.mp (show D ∈ P.key G s b y from k.symm ▸ dk)).1
  have inc : F ⊆ core G D := insert_subset (group_sub m p dk (w.live k)) fun _ i =>
    mem_core.mpr ⟨(mem_inter.mp i).1,fun _ => a.member (w.gap.prim b).left
      (mem_inter.mp i).1 (mem_inter.mp i).2⟩
  apply f.four.card_eq.ge.trans
  apply card_le_card
  intro v hv
  by_cases e : v = z
  · subst v; exact mem_inter.mpr ⟨zg,(mem_inter.mp hv).2⟩
  have hit : v ∈ F := mem_insert_of_mem hv
  have ne : v ≠ y := fun r => w.gap.out _ (r ▸ (mem_inter.mp hv).2)
  exact Walk.moves m p w k (all v (mem_erase.mpr ⟨ne,hit⟩) (perm F inc q v hit e))

namespace Start
variable (a : P.Start G r s x) (d : Division V)
    (cu : P.With G r u) (sub : ∀ i, s i ⊆ u i)
include a m

/- A reachable occupant is shared or a private member of the row. -/
include sub in
theorem inside_bound (dk : D ∈ K) :
    (P.group G s x b K ∩ s b).card ≤ (P.piece G s x b K ∩ s b).card +
      ((P.rows G r d).inside u (!b,D)).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro v hv
  obtain ⟨vg,own⟩ := mem_inter.mp hv
  by_cases sh : P.Shared G s v
  · exact mem_union_left _ (mem_inter.mpr ⟨mem_piece.mpr ⟨vg,sh⟩,own⟩)
  obtain ⟨l,k⟩ := mem_filter.mp vg
  obtain ⟨_,w⟩ := mem_holesAt.mp l
  obtain ⟨_,_,_,out⟩ := a.player d m w (k.symm ▸ dk : D ∈ P.key G s b v) (key_open k dk sh)
  apply mem_union_right
  unfold Rows.inside
  simp only [rows,Bool.not_not]
  exact mem_filter.mpr ⟨sub _ own,(mem_filter.mp out).2⟩

/- Private vertices outside and shared vertices outside occupy
distinct places in the universal clique beyond its four occupants. -/
include cu sub in
theorem outside_bound (dk : D ∈ K) (k : P.key G s b y = K)
    (priv : ¬ P.Shared G s x) :
    (P.piece G s x b K \ s b).card + ((P.rows G r d).outside u (!b,D)).card + 4 ≤
      (core G D).card := by
  have seen := (a.record (k.symm ▸ dk : D ∈ P.key G s b y)).1
  have seats' := seats (transfer_record (a.best.1 _).1.left cu.2.symm seen) (cu.1 b).1.left
  let A := P.piece G s x b K \ s b
  let B := (P.rows G r d).outside u (!b,D)
  have privateB (v) (hv : v ∈ B) : ¬ P.Shared G s v := by
    have emp := a.outside_empty d (i := (!b,D)) (y := v)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩)
    exact fun sh => sh (!b) emp
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun v hv h =>
    privateB v h (mem_piece.mp (mem_sdiff.mp hv).1).2
  have inc : A ∪ B ⊆ core G D \ u b := by
    intro v hv
    rcases mem_union.mp hv with i | i
    · obtain ⟨vp,out⟩ := mem_sdiff.mp i
      obtain ⟨vg,sh⟩ := mem_piece.mp vp
      have ne : v ≠ x := fun e => priv (e ▸ sh)
      have own := (a.gap.filled b v ne).resolve_left out
      exact mem_sdiff.mpr ⟨group_sub m a.peak dk vg,
        Finset.disjoint_right.mp (cu.1 b).1.disj (sub _ own)⟩
    obtain ⟨own,pl,n⟩ := (mem_pool d _).mp i
    obtain ⟨_,_,code,all,_⟩ := pl
    have eq := (Prod.mk.inj (Option.some.inj (code.symm.trans n))).2
    exact mem_sdiff.mpr ⟨mem_core.mpr ⟨(name_spec n).2,eq ▸ all⟩,
      Finset.disjoint_right.mp (cu.1 b).1.disj own⟩
  have le := card_le_card inc
  rw [card_union_of_disjoint dis] at le
  have sz := card_sdiff_add_card_inter (core G D) (u b)
  change A.card + B.card + 4 ≤ _
  omega

end Start
end ThreeEdges.Support.Policy
