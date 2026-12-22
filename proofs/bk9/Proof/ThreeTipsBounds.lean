import ThreeTipsStarts
import ThreeTipsInputs

/-! A353 v2 VIII §§4–5. Only separation of eligible initiators and the
incoming bound at a low are left to the joint-reference argument. -/

namespace BK9.V3.Partition
open Finset Inactive Static

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

namespace WitnessGroups
variable (s : WitnessGroups G J p q D W (typeURows G J q W) T)
  (sep : StartSeparation G p q D)
include s

theorem active_start (hx : x ∈ active J W (typeURows G J q W)) :
    GroupStart G p q D x ∨ ∃ w ∈ anchors G q.B x, Twins G x w := by
  obtain ⟨high,out⟩ := mem_sdiff.mp hx
  exact s.start_or_twin high (fun h => out (mem_typeURows.mpr ⟨high,h⟩))

include sep

theorem start_same (st : GroupStart G p q D x)
    (hy : y ∈ active J W (typeURows G J q W)) (e : J.Adj x y) :
    anchors G q.B x = anchors G q.B y := by
  rcases s.active_start hy with sy | twin
  · exact sep _ _ st sy (s.full.edges e)
  obtain ⟨_,fx⟩ := st.effect s.min
  exact (s.twin_same (mem_sdiff.mp hy).1 twin fx.own fx.saves (s.full.edges e.symm)).symm

theorem active_same (hx : x ∈ active J W (typeURows G J q W))
    (hy : y ∈ active J W (typeURows G J q W)) (e : J.Adj x y) :
    anchors G q.B x = anchors G q.B y := by
  rcases s.active_start hx with st | twin
  · exact s.start_same sep st hy e
  have h := s.high (mem_sdiff.mp hy).1
  exact s.twin_same (mem_sdiff.mp hx).1 twin h.mem (h.saves s.min s.stable.primary.flip)
    (s.full.edges e)

/-- One active neighbour already rules out the selective initiation. -/
theorem selective_fails (hx : x ∈ typeURows G J q W)
    (hy : y ∈ active J W (typeURows G J q W)) (e : J.Adj x y)
    (lab : q.right i = some (R,z)) (xr : x ∈ R) (only : Sole G R u) :
    ¬ Selective G q x R := by
  intro test
  obtain ⟨hw,hi⟩ := mem_filter.mp (s.inactive hx)
  have st : GroupStart G p q D x := .single (s.sole x hx) u
    ⟨s.tied,s.declared,⟨J,W,s.witness,hw,_,.single hi.ge lab xr only (s.sole x hx) test⟩,rfl⟩
  have eq := s.start_same sep st hy e
  have hit := mem_completions.mp (mem_highGroup G q.B y)
  rw [← eq] at hit
  exact e.ne.symm ((s.sole _ hx).2 y hit)

/-- The other neighbour off the inactive four is low, nonlarge, off
labels, and completes no B four. -/
theorem other_low (hx : x ∈ typeURows G J q W)
    (hy : y ∈ active J W (typeURows G J q W)) (e : J.Adj x y) :
    ∃ v ∈ lowPart J 4 W, J.Adj x v ∧ v ≠ y ∧ v ∉ four T x ∧
      ¬ Large G v ∧ Off q.right v ∧
      ¬ ∃ P ⊆ q.B, G.IsNClique 4 P ∧ Completes G P v := by
  obtain ⟨i,R,z,u,lab,xr,only,_,_⟩ := (mem_typeURows.mp hx).2
  have same := s.label_same lab hx (not_disjoint_iff.mpr ⟨x,xr,mem_insert_self ..⟩)
  have no := s.selective_fails sep hx hy e lab xr only
  unfold Selective at no
  push Not at no
  obtain ⟨_,v,hv,out,small,off,miss⟩ := no
  obtain ⟨hw,hi⟩ := mem_filter.mp (s.inactive hx)
  rw [← (s.full.saturated s.stable.primary.flip (s.min.degree_le _) hw hi.ge).2.2.1] at hv
  obtain ⟨vw,adj⟩ := mem_anchors.mp hv
  have notHigh : v ∉ highs J W := by
    intro h
    exact miss _ (filter_subset ..) ((s.high h).four s.min s.stable.primary.flip)
      (mem_completions.mp (mem_highGroup ..))
  have low : v ∈ lowPart J 4 W := by
    have := s.cap v vw
    have := s.full.critical.min_degree vw
    exact mem_filter.mpr ⟨vw,by
      by_contra diff
      exact notHigh (mem_filter.mpr ⟨vw,by omega⟩)⟩
  exact ⟨v,low,adj,fun eq => notHigh (eq.symm ▸ (mem_sdiff.mp hy).1),
    same ▸ out,small,off,by rintro ⟨P,sub,f,k⟩;exact miss P sub f k⟩

theorem typeU_cap (hx : x ∈ typeURows G J q W) :
    degIn J (active J W (typeURows G J q W)) x ≤ 1 := by
  by_contra! many
  obtain ⟨a,ha,b,hb,diff⟩ := one_lt_card.mp many
  obtain ⟨aa,ea⟩ := mem_anchors.mp ha
  obtain ⟨ab,eb⟩ := mem_anchors.mp hb
  obtain ⟨v,low,ev,va,out,_⟩ := s.other_low sep hx aa ea
  have vb : v ≠ b := fun eq => disjoint_left.mp StaticCore.high_low
    (mem_sdiff.mp ab).1 (eq ▸ low)
  have avoid (y) (hy : y ∈ active J W (typeURows G J q W)) : y ∉ T x :=
    fun hit => disjoint_left.mp StaticCore.high_low (mem_sdiff.mp hy).1
      ((s.inactive_label hx).2.1 hit)
  have vt : v ∉ T x := fun h => out (mem_insert_of_mem h)
  have sub : insert v (insert a (insert b (T x))) ⊆ anchors J W x := by
    refine insert_subset (mem_anchors.mpr ⟨(mem_filter.mp low).1,ev⟩)
      (insert_subset (mem_anchors.mpr ⟨(mem_filter.mp (mem_sdiff.mp aa).1).1,ea⟩)
        (insert_subset (mem_anchors.mpr ⟨(mem_filter.mp (mem_sdiff.mp ab).1).1,eb⟩) ?_))
    intro u hu
    exact mem_anchors.mpr ⟨(mem_filter.mp ((s.inactive_label hx).2.1 hu)).1,
      (s.inactive_label hx).2.2 _ (mem_insert_self ..) _ (mem_insert_of_mem hu)
        (fun eq => (s.labelled _ hx).1 (eq.symm ▸ hu))⟩
  have le := (card_le_card sub).trans (s.cap x (mem_filter.mp (s.inactive hx)).1)
  rw [card_insert_of_notMem (by simp [va,vb,vt]),
    card_insert_of_notMem (by simp [diff,avoid a aa]),card_insert_of_notMem (avoid b ab),
    (s.inactive_label hx).1] at le
  contradiction

theorem bounds (cap : ∀ v ∈ lowPart J 4 W,
    incoming J W (activeGroups G J q.B W (typeURows G J q W)) (typeURows G J q W) v ≤ 2) :
    GroupBounds G J p q D W (typeURows G J q W) :=
  ⟨fun _ hx _ hy => s.active_same sep hx hy,
    fun _ _ big size all _ hy => s.start_same sep (.large big size all) hy,
    cap,fun _ hx => s.typeU_cap sep hx⟩

end WitnessGroups

/-- Exact bridge to both original-witness inputs requested by Inactive.
Only the separation and low cap refer to the choice of joint reference. -/
theorem Witness.inactive_inputs (w : Witness G (q.H \ D) J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (decl : Declared G q D) (sep : StartSeparation G p q D)
    (cap : ∀ v ∈ lowPart J 4 W,
      incoming J W (activeGroups G J q.B W (typeURows G J q W)) (typeURows G J q W) v ≤ 2) :
    let U := typeURows G J q W
    let P := activeGroups G J q.B W U
    ∃ T, Data J W P U T ∧ Threes J W P U T (oppositeNode G J q.B W U) (countedContacts G q.B) := by
  obtain ⟨T,s⟩ := w.typeU_groups m t decl
  have bounds := s.bounds sep cap
  exact ⟨T,s.data bounds,s.threes bounds⟩

end BK9.V3.Partition
