import BlockedTip
import LocalGeometry

/-! # The only remaining Ore witness at a sink has nine vertices and no releasable low -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

open LowTriangle

theorem ore_nine (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (sink : Sink (P.Move G r K b) s)
    (j : Witness G (s b) J W) (ore : FiveOreOn J W) :
    W.card = 9 ∧ HasTerminal J W ∧ slack G (s b) J W = ∅ := by
  classical
  have cap := capJ m cur j
  have h := j.critical
  rcases ore_residue m sel cur sink j ore with
    ⟨nine,T,x,y,d,alt⟩ | ⟨_,_,⟨T,x,y,a,d,peel,ha,xa⟩,all⟩
  · have deg := d.degrees h (cap _ d.hx) (cap _ d.hy)
    refine ⟨nine,⟨_,_,_,d,deg.1,deg.2.1⟩,?_⟩
    rcases alt with done | ⟨a,xa,eq,bad⟩
    · exact done
    have ha : a ∈ slack G (s b) J W := eq.ge (mem_singleton_self _)
    have ar := (eligible_low m cur j sel ha).outside d h cap
    obtain ⟨p,pr,xp,pa,_⟩ := two_slots deg.2.2.1 ar xa
    have k := d.reverse_join h
    obtain ⟨z,zr,yz⟩ := k.second
    have both := nine_clique d h nine z zr
    exact ((blocked_tip m sel cur sink j ore d ar (mem_filter.mp ha).2 xa bad p pr pa xp).1
      z zr yz (both a ar (fun e => k.separate a ar xa (e ▸ yz)))
        (both p pr (fun e => k.separate p pr xp (e ▸ yz)))).elim
  have ar := ((d.high_cases ha).resolve_left xa.ne.symm).resolve_left
    (fun e => d.missing (e ▸ xa))
  have bad := all _ _ _ _ d ha xa
  have block := blocked_tip m sel cur sink j ore d ar (release_high m cur j ha) xa bad
  exfalso
  apply split_bridge h cap peel (clusters m cur j sel) d ha xa
  exact ⟨fun z hz xz => bad.2.1 z (release_high m cur j hz) (j.edges xz),
    fun _ _ t p pr pa xp ap => (block p pr pa xp).2 ap
      (all _ _ _ _ t (d.tip_high h cap).1 xa.symm),
    fun p pr pa xp => (block p pr pa xp).1⟩

section
variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (sink : Sink (P.Move G r K b) s)
    (j : Witness G (s b) J W) (ore : FiveOreOn J W)
include m sel cur sink j ore

omit sel sink ore in
/-- Every release in the witness is isolated even among releases on the whole side.
All side edges leaving the witness are single attachments to counted trees. -/
theorem quiet_contacts (nine : W.card = 9) (term : HasTerminal J W)
    (none : slack G (s b) J W = ∅) (vw : v ∈ W) (zs : z ∈ s b) (vz : G.Adj v z) :
    (Release G (s b) v → ¬ Release G (s b) z) ∧ (z ∉ W → Pendant G s b v z) := by
  classical
  obtain ⟨T,x,y,d,_,_⟩ := term
  have cap := capJ m cur j
  have high {u} (uw : u ∈ W) (ru : Release G (s b) u) : HighAt J W u := by
    have ne : degIn J W u ≠ 4 := fun e => notMem_empty u
      (none.le (mem_filter.mpr ⟨mem_filter.mpr ⟨uw,e⟩,ru⟩))
    have := j.critical.min_degree uw
    have := cap _ uw
    exact ⟨uw,by omega⟩
  have tips {u} (hu : HighAt J W u) : u = x ∨ u = y := by
    rcases d.high_cases hu with e | e | ur
    · exact .inl e
    · exact .inr e
    have h := (d.reduced_high j.critical cap).mpr ⟨ur,hu⟩
    have size := d.size_reduction j.critical
    have lt := degIn_card (G := reduced J W T x y) h.1
    have := h.2
    omega
  have contact (rv : Release G (s b) v) : z ∈ W ∧ J.Adj v z :=
    mem_anchors.mp ((j.saturated (cur.1.1.1 b).1 (m.degree_le _) vw (high vw rv).2.ge).2.2.1.ge
      (mem_anchors.mpr ⟨zs,vz⟩))
  constructor
  · intro rv rz
    obtain ⟨zw,e⟩ := contact rv
    rcases tips (high vw rv) with rfl | rfl <;> rcases tips (high zw rz) with eq | eq
    · exact vz.ne.symm eq
    · exact d.missing (eq ▸ e)
    · exact d.missing (eq ▸ e.symm)
    exact vz.ne.symm eq
  intro out
  exact pendant_of_missed m cur.1.1.1 j vw
    (mem_filter.mpr ⟨j.sub vw,fun rv => out (contact rv).1⟩) zs vz out

theorem ore_contacts (vw : v ∈ W) (zs : z ∈ s b) (vz : G.Adj v z) :
    (Release G (s b) v → ¬ Release G (s b) z) ∧ (z ∉ W → Pendant G s b v z) := by
  obtain ⟨nine,term,none⟩ := ore_nine m sel cur sink j ore
  exact quiet_contacts m cur j nine term none vw zs vz

omit cur in
/-- Even a departure justified by a different witness cannot remove a vertex of W. -/
theorem ore_stationary {t : Sides V} (path : Relation.ReflTransGen (P.Move G r K b) s t) :
    Witness G (t b) J W := by
  induction path with
  | refl => exact j
  | tail path step ih =>
    obtain ⟨F,dec,T,x,w,d,rfl,_⟩ := step
    obtain ⟨z,rz,xz⟩ := d.mate
    have out : x ∉ W := fun xw =>
      (ore_contacts m sel d.cur (sink_at sink path) ih ore xw rz.1 xz).1 (d.source m) rz
    refine ⟨?_,j.edges,j.critical⟩
    simp only [exchange,↓reduceIte]
    exact (subset_erase.mpr ⟨ih.sub,out⟩).trans (subset_insert ..)

end

end ThreeEdges.Support.Policy

namespace ThreeEdges
open SimpleGraph BK9 BK9.V3 BK9.V3.Partition Support.Policy

/-- Only the nine with no releasable low needs a new argument. -/
def NineInput : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Reverse.Minimum G → ∀ (P : Support.Policy V) (r : Sides V) (K : Holds V),
      P.Selected G r K → ∀ b s, (P.chosen G r).current K s → Sink (P.Move G r K b) s →
        ∀ (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V), Witness G (s b) J W →
          FiveOreOn J W → W.card = 9 → HasTerminal J W → slack G (s b) J W = ∅ → False

theorem from_nine (cases : NineInput) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k := by
  apply from_ore _ k hk
  intro V _ _ G _ m P r K sel b s cur sink J _ W j ore _
  obtain ⟨nine,term,none⟩ := ore_nine m sel cur sink j ore
  exact cases V G m P r K sel b s cur sink J W j ore nine term none

#print axioms Support.Policy.ore_nine
#print axioms Support.Policy.ore_stationary
#print axioms from_nine
#check @from_nine
end ThreeEdges
