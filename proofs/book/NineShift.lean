import NineMinimum

/-! # Disjoint replacement at a minimum -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

open Relation LowTriangle

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (few : P.Fewest G r K b s) (q : Quiet G (s b) J W)
    (d : LowTriangle J W T x y) (t : P.Trial G r K s b x w)
include m sel few q d t

local notation "s'" => exchange s b x w

theorem nine_shift (mem : W ∈ ores G (s b)) :
    P.Fewest G r K b s' ∧ ∃ U ∈ ores G (s' b), w ∈ U ∧ Disjoint W U ∧
      ores G (s' b) = insert U ((ores G (s b)).erase W) := by
  classical
  have hx := (d.tip_high q.1.critical (capJ m few.1 q.1)).1
  have allow : P.Allowed G r K b s s' :=
    ⟨⟨J,_,W,x,w,q.1,d.hx,hx.2.ge,t.hit,by simp [exchange],by cases b <;> simp [exchange]⟩,t.next⟩
  have pre := ReflTransGen.single allow
  have older {L} {H : SimpleGraph V} [DecidableRel H.Adj]
      (f : Witness G (s' b) H L) (ore : FiveOreOn H L) (out : w ∉ L) :
      L ∈ (ores G (s b)).erase W := by
    have dis := nine_escape m q.1 q.2.2.2 sel q.2.1 d t f
    refine mem_erase.mpr ⟨fun eq => Finset.disjoint_left.mp dis d.hx (eq.symm ▸ d.hx),
      mem_ores.mpr ⟨H,inferInstance,⟨?_,f.edges,f.critical⟩,ore⟩⟩
    intro v hv
    have vs := f.sub hv
    simp [exchange,show v ≠ w from fun e => out (e ▸ hv)] at vs
    exact vs.2
  obtain ⟨z,path,sink⟩ := terminal_exists (P.Move G r K b) s'
  have lt := (card_erase_lt_of_mem mem).trans_le (few.2 _ (pre.trans (move_allowed path)))
  obtain ⟨U,uz,out⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨H,dec,f,ore⟩ := sink_pool m sel t.next path sink uz
  have wu : w ∈ U := by_contra fun e => out (older f.1 ore e)
  have sub : ores G (s' b) ⊆ insert U ((ores G (s b)).erase W) := by
    intro L hl
    obtain ⟨I,ins,i,o⟩ := mem_ores.mp hl
    by_cases wl : w ∈ L
    · exact mem_insert.mpr (.inl (quiet_unique m t.next f.1 f.2.2.2 i
        (not_disjoint_iff.mpr ⟨w,wu,wl⟩)))
    exact mem_insert_of_mem (older i o wl)
  have le : (insert U ((ores G (s b)).erase W)).card ≤ (ores G (s b)).card := by
    rw [card_insert_of_notMem out,card_erase_of_mem mem]
    have := card_pos.mpr ⟨W,mem⟩
    omega
  exact ⟨⟨t.next,fun a p => (card_le_card sub).trans (le.trans (few.2 a (pre.trans p)))⟩,
    U,mem_ores.mpr ⟨H,dec,f.1,ore⟩,wu,nine_escape m q.1 q.2.2.2 sel q.2.1 d t f.1,
    eq_of_subset_of_card_le sub (le.trans (few.2 _ pre))⟩

local notation "Qx" => anchors G (s (!b)) x

/-- No common neighbour of consecutive tips lies outside their five. -/
theorem shift_common (mem : W ∈ ores G (s b)) (xz : G.Adj x z) (wz : G.Adj w z) :
    z ∈ Qx := by
  classical
  obtain ⟨few',U,hu,wu,dis,_⟩ := nine_shift m sel few q d t mem
  obtain ⟨H,dec,f,_⟩ := pool_quiet m sel few' hu
  rcases (few.1.1.1.1 b).2 z with zs | zs
  · have hx := (d.tip_high q.1.critical (capJ m few.1 q.1)).1
    have hw := quiet_high m t.next f.1 f.2.2.2 wu (t.reverse m).rel
    have zs' : z ∈ s' b := by simp [exchange,zs,xz.ne.symm]
    have zw := (mem_anchors.mp ((q.1.saturated (few.1.1.1.1 b).1 (m.degree_le _) d.hx
      hx.2.ge).2.2.1.ge (mem_anchors.mpr ⟨zs,xz⟩))).1
    have zu := (mem_anchors.mp ((f.1.saturated (t.next.1.1.1 b).1 (m.degree_le _) wu
      hw.2.ge).2.2.1.ge (mem_anchors.mpr ⟨zs',wz⟩))).1
    exact (Finset.disjoint_left.mp dis zw zu).elim
  exact mem_anchors.mpr ⟨zs,xz⟩

theorem shift_five (mem : W ∈ ores G (s b)) :
    carrier G Qx = insert x Qx ∧ G.IsNClique 5 (insert x Qx) ∧
      ∀ v ∈ insert x Qx, Permitted G (insert x Qx) v := by
  have cx : Completes G Qx x := fun _ h => (mem_anchors.mp h).2
  have clear := clear_nine m sel few.1 q.1 q.2.1 q.2.2.2 d
  have cs := few.1.1.1
  have ct := t.next.1.1
  have mob := mobile_of_clear m sel.best sel.backed cs t.rel clear
  have perm : Permitted G (insert x Qx) w := by
    have off := return_clear cs ct clear t.out
    obtain ⟨rw,h⟩ := return_release m cs.1 t.rel t.hit
      ((cs.1.swap_iff m.degree_le t.rel t.hit).mp ct.1)
    have back := (mobile_of_clear m sel.best sel.backed ct rw off).2.2
    rw [h,insert_erase (mem_insert_of_mem t.hit)] at back
    exact back
  refine ⟨Subset.antisymm ?_ (insert_subset (mem_carrier.mpr (.inr cx)) (contained G _)),
    (t.rel.face m cs.1).four.insert cx,?_⟩
  · intro v hv
    by_cases eq : v = x
    · exact mem_insert.mpr (.inl eq)
    rcases mem_carrier.mp hv with h | h
    · exact mem_insert_of_mem h
    exact mem_insert_of_mem (shift_common m sel few q d t mem
      (release_sees m sel cs t.rel _ hv eq) (h _ t.hit).symm)
  intro v _
  by_cases a : x = v
  · exact a ▸ mob.2.2
  by_cases c : w = v
  · exact c ▸ perm
  intro z out hz
  exact (out (mem_insert_of_mem (shift_common m sel few q d t mem
    (hz _ (mem_erase.mpr ⟨a,mem_insert_self ..⟩)).symm
    (hz _ (mem_erase.mpr ⟨c,mem_insert_of_mem t.hit⟩)).symm))).elim

#print axioms shift_five
end ThreeEdges.Support.Policy
