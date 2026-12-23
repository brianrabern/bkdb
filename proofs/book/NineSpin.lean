import NineEndgame

/-! # A tip carries its own triangle and a fixed label -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {F : SimpleGraph V} [DecidableRel F.Adj]

open Relation LowTriangle

variable {t h : Sides V}

structure Appears (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V)
    (K : Holds V) (b : Bool) (s : Sides V) (J : SimpleGraph V) [DecidableRel J.Adj]
    (W T : Finset V) (x y : V) : Prop where
  few : P.Fewest G r K b s
  mem : W ∈ ores G (s b)
  q : Quiet G (s b) J W
  d : LowTriangle J W T x y

def Spin (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V)
    (K : Holds V) (b : Bool) (s t : Sides V) : Prop :=
  ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj), ∃ W T x y w,
    P.Appears G r K b s J W T x y ∧ P.Trial G r K s b x w ∧ t = exchange s b x w

def Rep (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V)
    (K : Holds V) (b : Bool) (h : Sides V) (x : V) (T : Finset V) : Prop :=
  ∃ s, ReflTransGen (P.Spin G r K b) h s ∧
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj), ∃ W y, P.Appears G r K b s J W T x y

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)

namespace Appears
variable (a : P.Appears G r K b s J W T x y)
include a
theorem swap : P.Appears G r K b s J W T y x := ⟨a.few,a.mem,a.q,a.d.swap⟩

theorem rep (p : ReflTransGen (P.Spin G r K b) h s) : P.Rep G r K b h x T :=
  ⟨s,p,J,inferInstance,W,y,a⟩

theorem tri : G.IsNClique 3 T :=
  ⟨fun _ i _ j ne => a.q.1.edges (a.d.clique _ i _ j ne),a.d.size⟩

theorem sees : Completes G T x := fun _ i => a.q.1.edges (a.d.first _ i)

include m sel
theorem options : ∃ R : Finset V, 2 ≤ R.card ∧ ∀ w ∈ R, P.Trial G r K s b x w :=
  two_trials m sel a.few a.q a.d a.mem

theorem pot : (P.chosen G r).Potential G K b x := by
  classical
  exact ⟨s,a.few.1,clear_nine m sel a.few.1 a.q.1 a.q.2.1 a.q.2.2.2 a.d,
    release_high m a.few.1 a.q.1 (a.d.tip_high a.q.1.critical (capJ m a.few.1 a.q.1)).1⟩

theorem label : P.label G r x = insert x (anchors G (s (!b)) x) := by
  obtain ⟨w,t⟩ := nine_trial m sel a.few.1 a.q.1 a.q.2.1 a.q.2.2.2 a.d
  have mob := mobile_of_clear m sel.best sel.backed a.few.1.1.1 t.rel
    (clear_nine m sel a.few.1 a.q.1 a.q.2.1 a.q.2.2.2 a.d)
  exact (label_eq m sel.best a.few.1.1.1 mob t.rel).trans
    (shift_five m sel a.few a.q a.d t a.mem).1

theorem enter (e : P.Trial G r K s b x w) :
    ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj), ∃ U R z,
      P.Appears G r K b (exchange s b x w) F U R w z := by
  classical
  obtain ⟨few,U,mem,wu,_⟩ := nine_shift m sel a.few a.q a.d e a.mem
  obtain ⟨F,dec,q,_⟩ := pool_quiet m sel few mem
  obtain ⟨R,z,v,d,_,_⟩ := q.2.2.1
  have i : P.Appears G r K b (exchange s b x w) F U R z v := ⟨few,mem,q,d⟩
  have hw := quiet_high m few.1 q.1 q.2.2.2 wu (e.reverse m).rel
  rcases d.high_cases hw with eq | eq | far
  · exact ⟨F,dec,U,R,v,eq.symm ▸ i⟩
  · exact ⟨F,dec,U,R,z,eq.symm ▸ i.swap⟩
  have hi := (d.reduced_high q.1.critical (capJ m few.1 q.1)).mpr ⟨far,hw⟩
  have sz := d.size_reduction q.1.critical
  have := q.2.1
  have := degIn_card (G := reduced F U R z v) hi.1
  have := hi.2
  omega

end Appears

include m sel


theorem pot_pair (px : (P.chosen G r).Potential G K b x) (py : (P.chosen G r).Potential G K b y) (ne : x ≠ y) :
    G.Adj x y ↔ P.label G r x = P.label G r y := by
  have lab := labels (F := P.chosen G r) m sel.best sel.backed (fun _ cs => cs.1)
    (fun _ cs _ _ off rx => mobile_of_clear m sel.best sel.backed cs.1 rx off) K b
  exact System.potential_iff sel.rules lab sel.separated px py ne

theorem Appears.fixed (i : P.Appears G r K b s J W T x y) (vs : v ∈ s b) (e : G.Adj x v) :
    ¬ (P.chosen G r).Potential G K b v := by
  intro pv
  have eq := (pot_pair m sel (i.pot m sel) pv e.ne).mp e
  have lab := labels (F := P.chosen G r) m sel.best sel.backed (fun _ cs => cs.1)
    (fun _ cs _ _ off rx => mobile_of_clear m sel.best sel.backed cs.1 rx off) K b
  have mem := lab.own _ pv
  rw [← eq,i.label m sel] at mem
  exact Finset.disjoint_left.mp (i.few.1.1.1.1 b).1.disj vs
    (mem_anchors.mp ((mem_insert.mp mem).resolve_left e.ne.symm)).1

theorem spin_fixed (no : ¬ (P.chosen G r).Potential G K b v) (p : ReflTransGen (P.Spin G r K b) h s) :
    v ∈ s b ↔ v ∈ h b := by
  induction p with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨F,dec,U,R,u,z,w,i,t,rfl⟩ := e
    obtain ⟨H,ins,L,Q,a,k⟩ := i.enter m sel t
    have vu : v ≠ u := fun eq => no (eq.symm ▸ i.pot m sel)
    have vw : v ≠ w := fun eq => no (eq.symm ▸ k.pot m sel)
    simpa [exchange,vu,vw] using ih

#print axioms spin_fixed
end ThreeEdges.Support.Policy
