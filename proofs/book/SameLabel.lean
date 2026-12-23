import EightPlaces
import Partition.FreeOption

/-! # Players in one row are interchangeable -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Policy V}
    {r s t : Sides V} {b : Bool} {x y w : V}

/-- Permission follows a player to every other occurrence of the
same label. The two fives together form a clique. -/
theorem permission (m : Reverse.Minimum G) (br : P.Best G r)
    (cs : P.With G r s) (mob : P.mobile G s b x) (rx : Release G (s b) x)
    (p : P.Player G r w) (hw : w ∈ anchors G (s (!b)) x) :
    Permitted G (insert x (anchors G (s (!b)) x)) w := by
  obtain ⟨key,all⟩ := recorded m cs mob rx
  have code := p.only br cs key (contained G _ hw)
  rw [Bool.not_not] at code
  obtain ⟨_,_,n,_,F,sub,old,_,perm⟩ := p
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj (n.symm.trans code))
  let Q := anchors G (s (!b)) x
  have d : Completes G Q x := fun _ hv => (mem_anchors.mp hv).2
  have f := rx.face m cs.1
  have new := f.four.insert d
  have cross (u) (hu : u ∈ insert x Q) (v) (hv : v ∈ F) (ne : u ≠ v) : G.Adj u v := by
    rcases mem_insert.mp hu with rfl | h
    · exact all _ (sub hv) ne.symm
    exact f.sees h (sub hv) ne.symm
  have cl : G.IsClique (↑(F ∪ insert x Q : Finset V)) := by
    intro u hu v hv ne
    rcases mem_union.mp hu with i | i <;> rcases mem_union.mp hv with j | j
    · exact old.isClique i j ne
    · exact (cross _ j _ i ne.symm).symm
    · exact cross _ i _ j ne
    · exact new.isClique i j ne
  exact Permitted.transfer perm m cl subset_union_left subset_union_right new
    (mem_insert_of_mem hw)

theorem partner (m : Reverse.Minimum G) (br : P.Best G r) (a : P.Backed G r)
    (cs : P.With G r s) (mob : P.mobile G s b x) (rx : Release G (s b) x)
    (p : P.Player G r w) (hw : w ∈ anchors G (s (!b)) x) :
    P.trial G s b x w := by
  have perm := permission m br cs mob rx p hw
  have c : Completes G (anchors G (s (!b)) x) x := fun _ hv => (mem_anchors.mp hv).2
  refine ⟨hw,insertion m br a cs mob rx p hw,perm,?_⟩
  rw [unchanged (rx.face m cs.1) c perm (recorded m cs mob rx).2]
  exact mob.2.1

/-- A vertex entering the release side is itself releasable. -/
theorem return_release (m : Reverse.Minimum G) (cs : Complete G s)
    (rx : Release G (s b) x) (hw : w ∈ anchors G (s (!b)) x)
    (ok : Free G (insert w ((s b).erase x))) :
    Release G (exchange s b x w b) w ∧
    anchors G (exchange s b x w (!b)) w = (insert x (anchors G (s (!b)) x)).erase w := by
  have q := (rx.face m cs).four
  have p := (cs b).1
  have hole : Hole (s (!b)) ((s b).erase x) x :=
    ⟨Finset.disjoint_left.mp p.disj rx.1,notMem_erase _ _⟩
  have base := (p.omit_vertex rx.1 rx.2).flip
  have next := ((base.four_exits m.degree_le hole q.card_eq).2 w hw).1.flip
  have hw' := (mem_anchors.mp hw).1
  have fresh : Hole ((s b).erase x) ((insert x (s (!b))).erase w) w :=
    ⟨fun h => Finset.disjoint_right.mp p.disj hw' (mem_of_mem_erase h),notMem_erase _ _⟩
  have rw' : Release G (exchange s b x w b) w := by
    simp only [Release,exchange,↓reduceIte,mem_insert_self,erase_insert fresh.1,true_and]
    exact (next.feasible (m.degree_le w) fresh ok).2.1
  have e : (!b) ≠ b := by cases b <;> decide
  have c : Completes G (anchors G (s (!b)) x) x := fun _ hv => (mem_anchors.mp hv).2
  have f := (rx.face m cs).replace c hw
  have face : Face G (exchange s b x w (!b)) ((insert x (anchors G (s (!b)) x)).erase w) := by
    simpa only [exchange,ite_eq_right e] using f
  have wm : w ∈ insert x (anchors G (s (!b)) x) := mem_insert_of_mem hw
  exact ⟨rw',(rw'.identify m ((cs.swap_iff m.degree_le rx hw).mpr ok) face
    (mem_carrier.mpr (.inr fun _ h =>
      (q.insert c).isClique wm (mem_erase.mp h).2 (mem_erase.mp h).1.symm))).symm⟩

/-- A new recorded four through the entrant would have contained x
before the exchange. This would contradict clearance of x. -/
theorem return_clear (cs : P.With G r s)
    (ct : P.With G r (exchange s b x w))
    (off : P.clear G s b x) (out : w ∉ s b) : P.clear G (exchange s b x w) b w := by
  intro Q f mark hw
  have h : P.has G (exchange s b x w) b (carrier G Q) := ⟨mark,Q,f,rfl⟩
  obtain ⟨R,g,eq⟩ := (ct.transfer cs h).2
  have xm := off R g (eq.symm ▸ mark)
  have sub : R ⊆ exchange s b x w b := by
    simp only [exchange,↓reduceIte]
    exact fun v hv => mem_insert_of_mem (mem_erase.mpr ⟨fun e => xm (e ▸ hv),g.sub hv⟩)
  have inc : R ⊆ Q := by
    rw [← f.read (ct.1 b).1.left]
    exact subset_inter (fun v hv => eq ▸ contained G R hv) sub
  have same := eq_of_subset_of_card_le inc (by rw [f.four.card_eq,g.four.card_eq])
  exact out (g.sub (same.symm ▸ hw))

/-- A trial realizes its partner in the very next state. -/
theorem realized (m : Reverse.Minimum G) (br : P.Best G r)
    (cs : P.With G r s) (mob : P.mobile G s b x) (rx : Release G (s b) x)
    (test : P.trial G s b x w) :
    let t := exchange s b x w
    P.With G r t ∧ P.mobile G t b w ∧ Release G (t b) w := by
  have hw := test.1
  have ct := keep_trial m br cs rx mob.1 test
  have out := Finset.disjoint_right.mp (cs.1 b).1.disj (mem_anchors.mp hw).1
  obtain ⟨rw',eq⟩ := return_release m cs.1 rx hw test.2.1
  refine ⟨ct,⟨return_clear cs ct mob.1 out,?_⟩,rw'⟩
  rw [eq]
  refine ⟨test.2.2.2,?_⟩
  rw [insert_erase (mem_insert_of_mem hw)]
  exact test.2.2.1

theorem trial_iff (m : Reverse.Minimum G) (br : P.Best G r) (a : P.Backed G r)
    (cs : P.With G r s) (mob : P.mobile G s b x) (rx : Release G (s b) x)
    (hw : w ∈ anchors G (s (!b)) x) :
    P.trial G s b x w ↔ P.Player G r w := by
  refine ⟨fun test => ?_,fun p => partner m br a cs mob rx p hw⟩
  obtain ⟨ct,free,rel⟩ := realized m br cs mob rx test
  exact player_of_mobile m br ct free rel

#print axioms realized
#print axioms trial_iff
end ThreeEdges.Support.Policy
