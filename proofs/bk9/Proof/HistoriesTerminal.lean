import HistoriesCaseTwo

/-! A353 v2 VII §4. The declaration tests at an indexed terminal state
and the compulsory orientation with a maximal number of declarations. -/

namespace BK9.V3.Histories
open Finset Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q r : Position V} {L K : Lift V}
  {v : V} {D I J : Finset V} {M : SimpleGraph V} {S : Finset V}

/-- One uncounted index passes the ordinary test or the case 2 test.
Either test supplies the actual change of this index. -/
structure Test (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (L : Lift V) (I : Finset V) (v : V) : Prop where
  uncounted : ¬ CountedFour G L.state.B (L.rows I)
  condition : OrdinaryTest G p D L I v ∨ TwoTest G p D L I v

theorem Test.changing (h : Test G p D L I v) (m : Reverse.Minimum G)
    (g : BK9.V3.Partition.Stage G p D L) : Changing G p D L I := by
  rcases h.condition with a|b
  · obtain ⟨K,path,x,use⟩ := a.use
    exact use.site m (g.reached m path) path
  obtain ⟨K,path,x,y,z,use,_⟩ := b
  exact ⟨K,path,x,y,_,use.first (g.reached m path),use.row⟩

theorem Test.node (h : Test G p D L I v) (m : Reverse.Minimum G)
    (g : BK9.V3.Partition.Stage G p D L) :
    Node G (Wide G p) L.state D v (L.rows I) (mobileRows G p D L I) := by
  have f := (h.changing m g).index m g
  rcases h.condition with a|b
  · exact (a.node m g f h.uncounted).2
  exact (b.node m g f).2

/-- An actual declaration at a terminal stage. Both tests start at L.
Their two paths to uses are quantified independently inside Test. -/
structure Allowed (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (q : Position V) (v : V) : Prop where
  witness : ∃ M S, Witness G (q.H \ D) M S ∧ v ∈ S
  small : ¬ Large G v
  off : Off q.right v
  indices : ∃ L, L.state = q ∧ BK9.V3.Partition.Stage G p D L ∧
    ∃ I J, I ≠ J ∧ Test G p D L I v ∧ Test G p D L J v

theorem Allowed.eligible (a : Allowed G p D q v) (m : Reverse.Minimum G) :
    Eligible G p D q v := by
  refine ⟨a.witness,a.off,a.small,?_⟩
  obtain ⟨L,rfl,g,I,J,ne,i,j⟩ := a.indices
  exact ⟨_,_,_,_,i.node m g,j.node m g,
    (i.changing m g).separate m ((j.changing m g).index m g) ne⟩

def terminalRules (m : Reverse.Minimum G) (p : Position V) : Rules G p :=
  fixedRules m p (Allowed G p) (fun _ _ _ _ a => (a.eligible m).declare)

theorem initiation_commute (m : Reverse.Minimum G) (base : Tied G p q)
    {s : Position V} {l k : Trace V} {E : Finset V}
    (h : History (terminalRules m p) q l r D)
    (j : History (terminalRules m p.flip) q.flip k s E) :
    Apart G l k ∧ ∃ z, Walk (Wide G p) s.flip l z ∧ Walk (Wide G p.flip) r.flip k z.flip :=
  h.commute m base j

/-- The stage needed at the start of VIII. Every witness, including one
omitting edges of the ambient graph, is covered by the last field. -/
structure Compelled (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : Position V) (D : Finset V) (L : Lift V) : Prop
    extends BK9.V3.Partition.Stage G p D L where
  degree : ∀ d ∈ D, 4 ≤ degIn G L.state.H d
  witness : HasWitness G (L.state.H \ D)
  none : ∀ v, ¬ Allowed G p D L.state v

theorem Compelled.unique (h : Compelled G p D L) (w : Witness G (L.state.H \ D) M S)
    (hv : v ∈ S) (small : ¬ Large G v) (off : Off L.state.right v)
    (i : Test G p D L I v) (j : Test G p D L J v) : I = J := by
  by_contra ne
  exact h.none v ⟨⟨M,S,w,hv⟩,small,off,L,rfl,h.toStage,I,J,ne,i,j⟩

theorem Maximal.component (m : Reverse.Minimum G) (t : Tied G p q)
    (c : Compulsory G p q) (best : Maximal (terminalRules m p) q r D)
    (g : BK9.V3.Partition.Stage G p D L)
    (up : ReflTransGen (Transit G p D) (Lift.start r) L)
    (path : ReflTransGen (Transit G p D) L K) :
    Maximal (terminalRules m p) q K.state D ∧ Compelled G p D K := by
  have walk : ReflTransGen (Follow (terminalRules m p) D) r K.state :=
    project_follow m (up.trans path)
  have top := best.next walk
  have done := top.final m t c
  exact ⟨top,g.reached m path,done.degree,done.witness,done.none⟩

/-- VII §§1–4 with all initiation, index, terminal and declaration inputs
discharged. The input is an order-minimum counterexample in the original graph. -/
theorem terminal_choice (m : Reverse.Minimum G) :
    ∃ p q r D L, Tied G p q ∧ Compulsory G p q ∧ Maximal (terminalRules m p) q r D ∧
      ReflTransGen (Transit G p D) (Lift.start r) L ∧
      ∀ K, ReflTransGen (Transit G p D) L K →
        Maximal (terminalRules m p) q K.state D ∧ Compelled G p D K := by
  obtain ⟨p,q,t,c⟩ := compulsory_exists m
  obtain ⟨r,D,best⟩ := maximal_exists (terminalRules m p) q
  have ready := best.final m t c
  obtain ⟨L,up,g⟩ := stage_exists m ready.tied ready.toStage.declared
  exact ⟨p,q,r,D,L,t,c,best,up,fun _ path => best.component m t c g up path⟩

/-- Direct form for the joint reference in VIII. -/
theorem compelled_exists (m : Reverse.Minimum G) :
    ∃ p D L, ∀ K, ReflTransGen (Transit G p D) L K → Compelled G p D K := by
  obtain ⟨p,q,r,D,L,_,_,_,_,done⟩ := terminal_choice m
  exact ⟨p,D,L,fun K path => (done K path).2⟩

end BK9.V3.Histories
