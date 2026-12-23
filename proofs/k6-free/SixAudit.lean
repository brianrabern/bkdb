import Six

open BK9
open BK9.Six

example {V : Type*} [DecidableEq V] [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (d : ∀ v, _root_.SimpleGraph.degree G v ≤ 6) (free : _root_.SimpleGraph.CliqueFree G 3)
    (bad : ¬ _root_.SimpleGraph.Colorable G 5) :
    ∃ J R, Best G J R ∧ ColOn G R 2 ∧ ¬ ColOn G J 3 ∧
      (∀ x ∈ J, degIn G J x ≤ 4) ∧
      ∀ x, High G J x → 2 * degIn G (highs G J) x ≤
        (J.filter fun z => ¬ G.Adj z x ∧ degIn G J z = 3 ∧ degIn G R z = 3).card :=
  reduction d free bad

#print axioms BK9.Six.exchange_data
#print axioms BK9.Six.expansion
#print axioms BK9.Six.exclusive
#print axioms BK9.Six.reduction

/- The density hypothesis is expanded here so the only remaining
literature input to the numerical thresholds is visible. -/
example {V : Type*} [DecidableEq V] [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (d : ∀ v, _root_.SimpleGraph.degree G v ≤ 6) (free : _root_.SimpleGraph.CliqueFree G 3)
    (density : ∀ S : Finset V, Crit G 3 S →
      10 * S.card + 4 ≤ 3 * ∑ x ∈ S, (S.filter (G.Adj x)).card)
    (bad : ¬ _root_.SimpleGraph.Colorable G 5) :
    94 ≤ (Finset.univ.filter fun v => _root_.SimpleGraph.degree G v = 6).card ∧
    138 ≤ Fintype.card V :=
  counterexample_bounds d free (fun _ => density) bad

example {V : Type*} [DecidableEq V] [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (d : ∀ v, _root_.SimpleGraph.degree G v ≤ 6) (free : _root_.SimpleGraph.CliqueFree G 3)
    (no : ¬ CloseCycles G) : _root_.SimpleGraph.Colorable G 5 :=
  five_of_no_close_cycles d free no

#print axioms BK9.Six.local_cycles
#print axioms BK9.Six.one_group
#print axioms BK9.Six.private_bound
#print axioms BK9.Six.five_of_no_close_cycles
#print axioms BK9.Six.count_sixes
#print axioms BK9.Six.Ledger.order
#print axioms BK9.Six.counterexample_bounds
#print axioms BK9.Six.five_of_at_most_ninety_three
#print axioms BK9.Six.five_of_order_le_137

/- No order bound. Expand both the density input and the excluded square. -/
example {V : Type*} [DecidableEq V] [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (d : ∀ v, _root_.SimpleGraph.degree G v ≤ 6) (free : _root_.SimpleGraph.CliqueFree G 3)
    (density : ∀ S : Finset V, Crit G 3 S →
      10 * S.card + 4 ≤ 3 * ∑ x ∈ S, (S.filter (G.Adj x)).card)
    (no : ¬ ∃ p r t q, p ≠ t ∧ r ≠ q ∧ G.Adj p r ∧ G.Adj r t ∧ G.Adj t q ∧ G.Adj q p ∧
      G.degree p = 6 ∧ G.degree r = 6 ∧ G.degree t = 6 ∧ G.degree q = 6) :
    _root_.SimpleGraph.Colorable G 5 :=
  five_of_no_six_square d free (fun _ => density) no

#print axioms BK9.Six.terminal
#print axioms BK9.Six.Run.reentry
#print axioms BK9.Six.Track.grow
#print axioms BK9.Six.Terminal.alternate
#print axioms BK9.Six.Terminal.critical
#print axioms BK9.Six.Terminal.internal
#print axioms BK9.Six.Terminal.cycle
#print axioms BK9.Six.five_of_no_twinned_cycle
#print axioms BK9.Six.five_of_no_six_square

/- The two common-neighbour conditions quantify over the full graph. -/
example {V : Type*} [DecidableEq V] [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (d : ∀ v, _root_.SimpleGraph.degree G v ≤ 6) (free : _root_.SimpleGraph.CliqueFree G 3)
    (density : ∀ S : Finset V, Crit G 3 S →
      10 * S.card + 4 ≤ 3 * ∑ x ∈ S, (S.filter (G.Adj x)).card)
    (no : ¬ ∃ x p q y t u, x ≠ q ∧ p ≠ y ∧ t ≠ p ∧ u ≠ q ∧ t ≠ y ∧ u ≠ x ∧
      G.degree x = 6 ∧ G.degree p = 6 ∧ G.degree q = 6 ∧
      G.degree y = 6 ∧ G.degree t = 6 ∧ G.degree u = 6 ∧
      (∀ v, G.Adj x v ∧ G.Adj q v ↔ v = p ∨ v = t) ∧
      (∀ v, G.Adj p v ∧ G.Adj y v ↔ v = q ∨ v = u) ∧ ¬ G.Adj x y ∧ ¬ G.Adj t u) :
    _root_.SimpleGraph.Colorable G 5 :=
  five_of_no_tight_domino d free (fun _ => density) no

#print axioms BK9.Six.Run.first
#print axioms BK9.Six.Active.exclude
#print axioms BK9.Six.Run.drop
#print axioms BK9.Six.Terminal.drop
#print axioms BK9.Six.Terminal.joint
#print axioms BK9.Six.JointCycle.domino
#print axioms BK9.Six.five_of_no_joint_cycle
#print axioms BK9.Six.five_of_no_tight_domino

/- Filter degree-six vertices just once by their degree among the sixes. -/
example {V : Type*} [DecidableEq V] [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (d : ∀ v, _root_.SimpleGraph.degree G v ≤ 6) (free : _root_.SimpleGraph.CliqueFree G 3)
    (density : ∀ S : Finset V, Crit G 3 S →
      10 * S.card + 4 ≤ 3 * ∑ x ∈ S, (S.filter (G.Adj x)).card)
    (bip : ColOn G ((Finset.univ.filter fun v => G.degree v = 6).filter fun v =>
      5 ≤ ((Finset.univ.filter fun w => G.degree w = 6).filter (G.Adj v)).card) 2) :
    _root_.SimpleGraph.Colorable G 5 :=
  five_of_bipartite_layer d free (fun _ => density) bip

#print axioms BK9.Six.Run.locate
#print axioms BK9.Six.trace_family
#print axioms BK9.Six.Trace.split
#print axioms BK9.Six.Trace.different
#print axioms BK9.Six.Trace.four_roles
#print axioms BK9.Six.Trace.no_third
#print axioms BK9.Six.forced_colour
#print axioms BK9.Six.Family.unique
#print axioms BK9.Six.Family.matching
#print axioms BK9.Six.Family.two
#print axioms BK9.Six.Family.twin_four
#print axioms BK9.Six.Family.layer_sub
#print axioms BK9.Six.five_of_bipartite_layer

#print axioms BK9.Six.Trace.fork
#print axioms BK9.Six.Fork.pattern
#print axioms BK9.Six.Fork.chains
#print axioms BK9.Six.Trace.contact
#print axioms BK9.Six.Trace.separate
#print axioms BK9.Six.Trace.first_departure
#print axioms BK9.Six.Trace.final_contact
#print axioms BK9.Six.Example19.witness

/- Each centre has six degree-six neighbours and sees three pairwise
anticomplete induced odd cycles in the graph on degree-six vertices. -/
example {V : Type*} [DecidableEq V] [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (d : ∀ v, _root_.SimpleGraph.degree G v ≤ 6) (free : _root_.SimpleGraph.CliqueFree G 3)
    (density : ∀ S : Finset V, Crit G 3 S →
      10 * S.card + 4 ≤ 3 * ∑ x ∈ S, (S.filter (G.Adj x)).card)
    (ind : ∀ p q, Centre G p → Centre G q → ¬ G.Adj p q) :
    _root_.SimpleGraph.Colorable G 5 :=
  five_of_independent_centres d free (fun _ => density) ind

#print axioms BK9.Six.Run.finish
#print axioms BK9.Six.Trace.recut
#print axioms BK9.Six.LowRun.freeze
#print axioms BK9.Six.Trace.Final.freeze
#print axioms BK9.Six.Trace.timing
#print axioms BK9.Six.Trace.Final.arrival
#print axioms BK9.Six.Trace.Final.promote
#print axioms BK9.Six.Trace.Final.missing_disjoint
#print axioms BK9.Six.Trace.common_unique
#print axioms BK9.Six.Trace.Final.three_cycles
#print axioms BK9.Six.Family.three_at
#print axioms BK9.Six.Family.adjacent_centres
#print axioms BK9.Six.five_of_independent_centres

/- Each of the two centres has its own packing outside the same cycle. -/
example {V : Type*} [DecidableEq V] [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (d : ∀ v, _root_.SimpleGraph.degree G v ≤ 6) (free : _root_.SimpleGraph.CliqueFree G 3)
    (density : ∀ S : Finset V, Crit G 3 S →
      10 * S.card + 4 ≤ 3 * ∑ x ∈ S, (S.filter (G.Adj x)).card)
    (no : ¬ ∃ C, SixCycle G C ∧ ∃ p ∈ C, ∃ i ∈ C, G.Adj p i ∧ Centre G p ∧ Centre G i ∧
      PackedAt G C p ∧ PackedAt G C i) :
    _root_.SimpleGraph.Colorable G 5 :=
  five_of_no_adjacent_packings d free (fun _ => density) no

#print axioms BK9.Six.Trace.mate_apart
#print axioms BK9.Six.Trace.Final.packing
#print axioms BK9.Six.Family.packed
#print axioms BK9.Six.five_of_no_adjacent_packings
#print axioms BK9.Six.consecutive
#print axioms BK9.Six.Reciprocal.end_role
#print axioms BK9.Six.Reciprocal.overlap
#print axioms BK9.Six.Reciprocal.second
#print axioms BK9.Six.Reciprocal.double_contact
#print axioms BK9.Six.Reciprocal.distinct_contacts
#print axioms BK9.Six.Reciprocal.simultaneous
#print axioms BK9.Six.Example150.witness
