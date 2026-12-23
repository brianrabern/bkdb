import VacancyFill
import CanonicalRows

/-! # Comparing fillings of the same vacancy -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {s t u r : Sides V} {b : Bool} {x y z : V}
    {D : Finset V} {K : Key V}

structure Start (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r s : Sides V) (x : V) : Prop where
  best : P.Best G r
  gap : Gap G s x
  eq : P.upper G s = P.upper G r
  peak : P.Peak G s

theorem start (m : Reverse.Minimum G) (br : P.Best G r) (a : P.Backed G r)
    (cu : P.With G r u) (rx : Release G (u b) x) (off : P.clear G u b x) :
    ∃ s, P.Start G r s x ∧ s b = (u b).erase x ∧ s (!b) = u (!b) ∧ ∀ i, s i ⊆ u i := by
  let s : Sides V := fun i => (u i).erase x
  have out := Finset.disjoint_left.mp (cu.1 b).1.disj rx.1
  have e : s (!b) = u (!b) := erase_eq_of_notMem out
  have g : Gap G s x := by
    have prim : Primary G (s b) (s (!b)) := by
      rw [e]; exact (cu.1 b).1.omit_vertex rx.1 rx.2
    refine ⟨?_,fun _ => notMem_erase _ _,fun i v ne => ((cu.1 i).2 v).imp
      (fun h => mem_erase.mpr ⟨ne,h⟩) (fun h => mem_erase.mpr ⟨ne,h⟩)⟩
    intro i
    by_cases ib : i = b
    · subst i; exact prim
    rw [Bool.eq_not_of_ne ib,Bool.not_not]
    exact prim.flip
  have keep {i A} (d : P.has G r i A) : P.has G s i A := by
    have h := transfer_record (br.1 _).1.left cu.2.symm d
    by_cases ib : i = b
    · subst i
      obtain ⟨mark,Q,f,rfl⟩ := h
      exact ⟨mark,Q,⟨fun v hv => mem_erase.mpr ⟨fun z => off Q f mark (z ▸ hv),f.sub hv⟩,
        f.four,f.extendsTo⟩,rfl⟩
    rw [Bool.eq_not_of_ne ib] at h ⊢
    obtain ⟨mark,Q,f,rfl⟩ := h
    rw [← e] at f
    exact ⟨mark,Q,f,rfl⟩
  have ext : P.Ext G r s := by
    refine ⟨?_,fun _ _ _ h => keep h⟩
    intro q h
    obtain ⟨A,k,le⟩ := mem_upper.mp h
    exact mem_upper.mpr ⟨A,keep k,le⟩
  obtain ⟨eq,p⟩ := br.flat m a g ext
  exact ⟨s,⟨br,g,eq,p⟩,rfl,e,fun _ => erase_subset ..⟩

namespace Start
variable (a : P.Start G r s x) (d : Division V)

include a in
theorem record (k : D ∈ P.key G s b y) :
    P.has G r b D ∧ y ∈ D :=
  ⟨transfer_record (a.gap.prim _).left a.eq (mem_key.mp k).1,(mem_key.mp k).2⟩

include a in
theorem outside_empty {i : Id V} (v : y ∈ (P.rows G r d).pool i (univ : Finset V)) :
    P.key G s i.1 y = ∅ := by
  obtain ⟨_,p,n⟩ := (mem_pool d _).mp v
  apply eq_empty_of_forall_notMem
  intro A k
  obtain ⟨h,m⟩ := a.record k
  have eq := p.only a.best (show P.With G r r from ⟨a.best.1,rfl⟩) h m
  have e := (Prod.mk.inj (Option.some.inj (n.symm.trans eq))).1
  exact (show ∀ b : Bool, b ≠ !b by decide) i.1 e

/- A player cannot change membership on the side from which it
can be released. There its key is empty. -/
include a in
theorem stationary (w : P.Walk G s x t y) (i : Id V) :
    (P.rows G r d).outside t i = (P.rows G r d).outside s i := by
  induction w with
  | start => rfl
  | @more t u y z b w g eq e o old k used ih =>
    rw [← ih]
    ext v
    rw [Rows.outside,Rows.outside,mem_pool,mem_pool]
    apply and_congr_left
    intro valid
    have empty := a.outside_empty d (i := i) ((mem_pool d _).mpr ⟨mem_univ v,valid⟩)
    change v ∈ u i.1 ↔ v ∈ t i.1
    by_cases ib : i.1 = b
    · rw [ib] at empty ⊢
      have vy : v ≠ y := fun h => used (h ▸ empty)
      have vz : v ≠ z := fun h => used (k.trans (h ▸ empty))
      simp [e,vy,vz]
    rw [Bool.eq_not_of_ne ib,o]

theorem erase_fill (h : Gap G t y) (sub : ∀ i, t i ⊆ u i) (c : Complete G u) (i : Id V) :
    ((P.rows G r d).outside u i).erase y = (P.rows G r d).outside t i := by
  ext v
  rw [mem_erase,Rows.outside,Rows.outside,mem_pool,mem_pool]
  have inc : v ≠ y → v ∈ u i.1 → v ∈ t i.1 := fun ne hv =>
    (h.filled i.1 v ne).resolve_right fun l =>
      Finset.disjoint_left.mp (c i.1).1.disj hv (sub _ l)
  exact ⟨fun z => ⟨inc z.1 z.2.1,z.2.2⟩,fun z =>
    ⟨fun e => h.out _ (e ▸ z.1),sub _ z.1,z.2⟩⟩

variable (m : Reverse.Minimum G)
include a m

/-- Every opening fills to a mobile release with the prescribed name. -/
theorem player (w : P.Walk G s x t y) (k : D ∈ P.key G s b y)
    (op : P.key G s (!b) y = ∅) :
    ∃ v, P.With G r v ∧ (∀ i, t i ⊆ v i) ∧
      y ∈ (P.rows G r d).outside v (!b,D) := by
  have ok := (w.free a.peak (!b)).mpr op
  obtain ⟨v,c,e,o,sub⟩ := fill m w.gap ok
  rw [Bool.not_not] at o
  have eq := w.eq.trans a.eq
  have ext : P.Ext G r t := ⟨eq.ge,fun _ _ _ h =>
    transfer_record (a.best.1 _).1.left eq.symm h⟩
  have grow := ext.trans (Ext.of_sub sub)
  have cv : P.With G r v := ⟨c,(eq_of_subset_of_card_le grow.up (a.best.2 _ c grow.keep)).symm⟩
  have ry : Release G (v (!b)) y := by
    rw [e]
    exact ⟨mem_insert_self ..,by rw [erase_insert (w.gap.out _)]; exact
      ((w.gap.prim (!b)).feasible (m.degree_le y) (w.gap.hole _) ok).2.1⟩
  have off : P.clear G v (!b) y := by
    intro R f mark yr
    have recR : P.has G v (!b) (carrier G R) := ⟨mark,R,f,rfl⟩
    have mem : carrier G R ∈ P.key G s (!b) y := mem_key.mpr
      ⟨transfer_record (c _).1.left (cv.2.trans a.eq.symm) recR,contained G R yr⟩
    rw [op] at mem
    exact notMem_empty _ mem
  obtain ⟨seen,yd⟩ := a.record k
  obtain ⟨R,f,h⟩ := (transfer_record (a.best.1 _).1.left cv.2.symm seen).2
  have same : carrier G (anchors G (v (!(!b))) y) = D := by
    have id := ry.identify m c (by simpa using f : Face G (v (!(!b))) R) (h.symm ▸ yd)
    rw [← id,h]
  have mob : P.mobile G v (!b) y := by
    refine ⟨off,?_,?_⟩
    · rw [same,Bool.not_not]; exact seen.1
    intro z out hit
    have cy : Completes G (anchors G (v (!(!b))) y) y := fun _ hv => (mem_anchors.mp hv).2
    rw [erase_insert cy.outside] at hit
    have zd : z ∈ D := same ▸ mem_carrier.mpr (.inr hit)
    exact ((mem_core.mp (universal m a.peak (mem_holesAt.mpr ⟨_,w⟩) k)).2 _ zd
      (fun e => out (mem_insert.mpr (.inl e)))).symm
  refine ⟨v,cv,sub,(mem_pool d _).mpr ⟨ry.1,player_of_mobile m a.best cv mob ry,?_⟩⟩
  rw [read_name m a.best cv mob ry,same]

end Start
#print axioms Start.player
end ThreeEdges.Support.Policy
