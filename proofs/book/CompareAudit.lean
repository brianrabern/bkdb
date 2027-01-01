import ExteriorCapacity
import SmallPosition
import TransportReserve
import AlignmentBrooks
import SharedRow
import BlankDistance
import SinkPalette
import UsableExits
import PaletteBrooks
import PalettePairs
import OneVeto
import CyclePacking
import AgreeRows
import Singletons
import Columns
import Patterns
import TwoArrowsLimit
import TwoTails
import BitStars
import BitMixed
import BitDefect
import Excess
import BookAudit
import CutBalance
import DeletionCut
import EndpointLift
import AllDegrees

/-! Compare the two bkdb routes after BookAudit has checked the
standalone proof. This module is never imported by either proof. -/
open Lean

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  let some idx := env.getModuleIdxFor? n | return
  let mod := env.header.moduleNames[idx.toNat]!
  -- These libraries have no imports from bkdb.
  if [`Mathlib, `Lean, `Init, `Batteries, `Std, `Aesop, `Qq, `ProofWidgets,
      `Plausible, `ImportGraph, `LeanSearchClient].contains mod.getRoot then return
  modify (·.insert n)
  let some ci := env.find? n | return
  for k in ci.type.getUsedConstants do visit env k
  if let some v := ci.value? (allowOpaque := true) then
    for k in v.getUsedConstants do visit env k

run_cmd do
  let env ← getEnv
  let bounds := [``BK9.V3.CriticalOn.density_cut, ``BK9.V3.CriticalOn.density_bound,
    ``BK9.V3.CriticalOn.non_ore_bound]
  let density := ``BK9.V3.CriticalOn.ore_iff :: bounds
  let shared := bounds ++ [``BK9.V3.Partition.cost, ``BK9.V3.Partition.two_low_cut]
  for root in [``ThreeEdges.Boundary.signal_colour, ``ThreeEdges.Boundary.collision,
      ``ThreeEdges.Boundary.exterior, ``ThreeEdges.Boundary.Conserved.rainbow,
      ``ThreeEdges.Boundary.separate_ends, ``ThreeEdges.Boundary.at_most_two,
      ``ThreeEdges.Boundary.Cover.dichotomy, ``ThreeEdges.Boundary.parallel,
      ``ThreeEdges.Boundary.same_bridges, ``ThreeEdges.Boundary.silent_side,
      ``ThreeEdges.Boundary.peel_step, ``ThreeEdges.Boundary.Base.transfer,
      ``ThreeEdges.Boundary.Base.no_fork, ``ThreeEdges.Boundary.Back.via,
      ``ThreeEdges.Boundary.sparse_network, ``ThreeEdges.Boundary.end_ports,
      ``ThreeEdges.Boundary.Passage.reverse_response, ``ThreeEdges.Boundary.Terminal.two_entries,
      ``ThreeEdges.Boundary.Terminal.four, ``ThreeEdges.Boundary.terminal_cut,
      ``ThreeEdges.Boundary.incoming_ore, ``ThreeEdges.Boundary.few_odd_ore,
      ``ThreeEdges.Boundary.Trials.impossible, ``ThreeEdges.Boundary.spare_preserves,
      ``ThreeEdges.Boundary.Passage.move, ``ThreeEdges.Boundary.transport,
      ``ThreeEdges.Boundary.no_convergence, ``ThreeEdges.Boundary.no_parallel_triangle,
      ``ThreeEdges.Boundary.no_two_components, ``ThreeEdges.Boundary.sparse_cut_ore,
      ``ThreeEdges.Boundary.Score.single_colour, ``ThreeEdges.Boundary.Score.preserve_class,
      ``ThreeEdges.Boundary.Score.three_moves, ``ThreeEdges.Boundary.private_colour,
      ``ThreeEdges.Boundary.no_independent_three, ``ThreeEdges.Boundary.no_parallel_independent,
      ``ThreeEdges.Boundary.parallel_bound, ``ThreeEdges.Boundary.no_full_bundle,
      ``ThreeEdges.Boundary.Terminal.two_sources, ``ThreeEdges.Boundary.silent_leaf,
      ``ThreeEdges.Boundary.leaf_diverges, ``ThreeEdges.Boundary.Source.diverges,
      ``ThreeEdges.Boundary.no_leaf, ``ThreeEdges.Boundary.leaf_ore,
      ``ThreeEdges.Boundary.no_source_pair, ``ThreeEdges.Boundary.four_pieces,
      ``ThreeEdges.Boundary.three_piece_ore,
      ``ThreeEdges.Boundary.Sensitive.choices, ``ThreeEdges.Boundary.Projection.eliminate,
      ``ThreeEdges.Boundary.Projection.propagate, ``ThreeEdges.Boundary.Projection.forced_cut,
      ``ThreeEdges.Boundary.Projection.adjacent, ``ThreeEdges.Boundary.Projection.same_response,
      ``ThreeEdges.Boundary.Projection.terminal_joint,
      ``ThreeEdges.Boundary.ReturnTree.no_orbit,
      ``ThreeEdges.Boundary.ReturnTree.Tree.gained,
      ``ThreeEdges.Boundary.ReturnTree.bypass,
      ``ThreeEdges.Boundary.ReturnTree.triple_count,
      ``ThreeEdges.Boundary.ReturnTree.double,
      ``ThreeEdges.Boundary.ReturnTree.jump,
      ``ThreeEdges.Boundary.ReturnTree.Tree.no_gain,
      ``ThreeEdges.Boundary.ReturnTree.Tree.excludes,
      ``ThreeEdges.Boundary.ReturnTree.no_three_arrivals,
      ``ThreeEdges.Boundary.ReturnTree.arrival_bound,
      ``ThreeEdges.Boundary.ReturnTree.same_swap,
      ``ThreeEdges.Boundary.ReturnTree.TrialsAt.common,
      ``ThreeEdges.Boundary.ReturnTree.across,
      ``ThreeEdges.Boundary.ReturnTree.end_tree,
      ``ThreeEdges.Boundary.ReturnTree.end_lock,
      ``ThreeEdges.Boundary.ReturnTree.end_trials,
      ``ThreeEdges.Boundary.ReturnTree.end_reply,
      ``ThreeEdges.Boundary.ReturnTree.two_feeders,
      ``ThreeEdges.Boundary.ReturnTree.single_feeder_ore,
      ``ThreeEdges.Boundary.ReturnTree.pinned,
      ``ThreeEdges.Boundary.ReturnTree.paint,
      ``ThreeEdges.Boundary.ReturnTree.four_support,
      ``ThreeEdges.Boundary.ReturnTree.reserve,
      ``ThreeEdges.Boundary.ReturnTree.origin,
      ``ThreeEdges.Boundary.ReturnTree.unique_destination,
      ``ThreeEdges.Boundary.ReturnTree.flood,
      ``ThreeEdges.Boundary.ReturnTree.offer_owner,
      ``ThreeEdges.Boundary.ReturnTree.many_feeders,
      ``ThreeEdges.Boundary.ReturnTree.many_feeders_ore,
      ``ThreeEdges.Boundary.ReturnTree.source_double,
      ``ThreeEdges.Boundary.ReturnTree.split_choices,
      ``ThreeEdges.Boundary.ReturnTree.independent_choices,
      ``ThreeEdges.Boundary.ReturnTree.split_leaves_ore,
      ``ThreeEdges.Boundary.ReturnTree.Face.exchange,
      ``ThreeEdges.Boundary.ReturnTree.face_switch,
      ``ThreeEdges.Boundary.ReturnTree.same_ports,
      ``ThreeEdges.Boundary.ReturnTree.install,
      ``ThreeEdges.Boundary.ReturnTree.majority_ore,
      ``ThreeEdges.Boundary.Links.cover, ``ThreeEdges.Boundary.Links.one_centre,
      ``ThreeEdges.Boundary.Links.together_outside, ``ThreeEdges.Boundary.Links.triple,
      ``ThreeEdges.Boundary.Links.common_pair, ``ThreeEdges.Boundary.Links.across,
      ``ThreeEdges.Boundary.Links.four_neighbours,
      ``ThreeEdges.Support.Policy.Offer.private_excludes, ``ThreeEdges.Support.Policy.Offer.other_four,
      ``ThreeEdges.Support.Policy.Offer.rival_exit, ``ThreeEdges.Support.Policy.Offer.common_exterior,
      ``ThreeEdges.Support.Policy.Offer.charge, ``ThreeEdges.Support.Policy.Offer.exterior_alternative,
      ``ThreeEdges.LowShore.complement_connected,
      ``ThreeEdges.LowShore.clique,
      ``ThreeEdges.LowShore.low_child,
      ``ThreeEdges.LowShore.thin,
      ``ThreeEdges.LowShore.no_pair,
      ``ThreeEdges.Support.Policy.Offer.ReturnOn.rim,
      ``ThreeEdges.Support.Policy.Offer.ReturnOn.high_from,
      ``ThreeEdges.Support.Policy.Offer.ReturnOn.two_outlets,
      ``ThreeEdges.Support.Policy.Offer.ReturnOn.reaches,
      ``ThreeEdges.Support.Policy.Offer.ReturnOn.lone_pair,
      ``ThreeEdges.Support.Policy.Offer.ReturnOn.lone_private,
      ``ThreeEdges.Support.Policy.Offer.ReturnOn.two_highs,
      ``ThreeEdges.Support.Policy.Offer.ReturnOn.four,
      ``ThreeEdges.Support.Policy.Offer.Erasure.every,
      ``ThreeEdges.Support.Policy.Offer.minimum_exterior,
      ``ThreeEdges.Support.Policy.Offer.blank_exterior,
      ``ThreeEdges.Support.Policy.Offer.ReturnOn.growth,
      ``ThreeEdges.Support.Policy.Offer.StrongExterior.family,
      ``ThreeEdges.Support.Policy.Offer.StrongExterior.capacity,
      ``ThreeEdges.Support.Policy.Offer.Erasure.capacity,
      ``ThreeEdges.Support.Policy.only_missing,
      ``ThreeEdges.Support.Policy.last_neighbour,
      ``ThreeEdges.Support.Policy.Entry.crossing_bound,
      ``ThreeEdges.Support.Policy.Entry.growth,
      ``ThreeEdges.Support.Policy.family_growth,
      ``ThreeEdges.Support.Policy.last_free,
      ``ThreeEdges.Support.Policy.family_budget,
      ``ThreeEdges.Support.Policy.banks_disjoint,
      ``ThreeEdges.Support.Policy.bank_low,
      ``ThreeEdges.Support.Policy.component_budget,
      ``ThreeEdges.Support.Policy.Offer.entry_at,
      ``ThreeEdges.Support.Policy.Offer.single_entry,
      ``ThreeEdges.Support.Policy.Offer.entry,
      ``ThreeEdges.Support.Policy.Offered.demand,
      ``ThreeEdges.Support.Policy.offers_bound,
      ``ThreeEdges.Support.Policy.split_bound,
      ``ThreeEdges.Support.Policy.Offer.split_exits,
      ``ThreeEdges.Support.Policy.minimum_splits,
      ``ThreeEdges.Palette.locked_product,
      ``ThreeEdges.Palette.two_locks,
      ``ThreeEdges.Palette.touch,
      ``ThreeEdges.Palette.two_ends,
      ``ThreeEdges.Palette.unique_two_cut,
      ``ThreeEdges.Support.Policy.Entry.growth_cut,
      ``ThreeEdges.Support.Policy.Entry.all_exits,
      ``ThreeEdges.Support.Policy.Returns.contains_target,
      ``ThreeEdges.Support.Policy.Offer.private_price,
      ``ThreeEdges.Support.Policy.Returns.progress,
      ``ThreeEdges.Support.Policy.disagreement_growth,
      ``ThreeEdges.Support.Policy.row_splits,
      ``ThreeEdges.Support.Policy.minimum_splits_of_size,
      ``ThreeEdges.Support.Policy.Offer.pool_splits,
      ``ThreeEdges.Support.Policy.Offer.return_exits,
      ``ThreeEdges.Support.Policy.Offer.minimum_exits,
      ``ThreeEdges.Support.Policy.Offer.meets_old,
      ``ThreeEdges.Support.Policy.Offer.unique_introduction,
      ``ThreeEdges.Support.Policy.Offer.avoids_small,
      ``ThreeEdges.Support.Policy.Offer.small_after,
      ``ThreeEdges.Support.Policy.Base.pays,
      ``ThreeEdges.Support.Policy.LinkedByWitnesses.merge,
      ``ThreeEdges.Support.Policy.LinkedByWitnesses.closed_pair,
      ``ThreeEdges.Support.Policy.LinkedByWitnesses.same_union,
      ``ThreeEdges.Support.Policy.overlap_inside,
      ``ThreeEdges.Support.Policy.simultaneous_avoidance,
      ``ThreeEdges.Support.Policy.Projection.onto,
      ``ThreeEdges.Support.Policy.Projection.reflect,
      ``ThreeEdges.Support.Policy.Projection.inner_mass,
      ``ThreeEdges.Support.Policy.Projection.exits_shadow,
      ``ThreeEdges.Support.Policy.Projection.guards,
      ``ThreeEdges.Support.Policy.Projection.missing_card,
      ``ThreeEdges.Support.Policy.Projection.pays,
      ``ThreeEdges.Support.Policy.Projection.cohesive,
      ``ThreeEdges.Support.Policy.Cohesive.union,
      ``ThreeEdges.Support.Policy.Cohesive.attach,
      ``ThreeEdges.Support.Policy.Cohesive.merge,
      ``ThreeEdges.Support.Policy.Guard.traps,
      ``ThreeEdges.Support.Policy.Cohesive.closed_pair,
      ``ThreeEdges.Support.Policy.Projection.identifies,
      ``ThreeEdges.Support.Policy.fixed_exit_count,
      ``ThreeEdges.Support.Policy.InCatalogue.recorded,
      ``ThreeEdges.Support.Policy.Recorded.unique,
      ``ThreeEdges.Support.Policy.Recorded.draw,
      ``ThreeEdges.Support.Policy.Cohesive.family,
      ``ThreeEdges.Support.Policy.Cohesive.draw_family,
      ``ThreeEdges.Support.Policy.Recorded.family,
      ``ThreeEdges.Support.Policy.Recorded.closure,
      ``ThreeEdges.Support.Policy.Recorded.triple,
      ``ThreeEdges.Support.Policy.colour_by_transport,
      ``ThreeEdges.Support.Policy.extremal_rivals,
      ``ThreeEdges.Support.Policy.colour_by_five,
      ``ThreeEdges.Support.Policy.Offer.confined,
      ``ThreeEdges.Support.Policy.Offer.forced_hole,
      ``ThreeEdges.Support.Policy.Guard.holes_or_exits,
      ``ThreeEdges.Support.Policy.live_guard,
      ``ThreeEdges.Support.Policy.reserve,
      ``ThreeEdges.Support.Policy.Offer.ten,
      ``ThreeEdges.Alignment.solve, ``ThreeEdges.Alignment.complete_cut,
      ``ThreeEdges.Alignment.brooks, ``ThreeEdges.Alignment.exits,
      ``ThreeEdges.Boundary.Links.sink_paths, ``ThreeEdges.Boundary.Links.complementary,
      ``ThreeEdges.Boundary.two_piece_ore,
      ``ThreeEdges.Boundary.ore_separation, ``ThreeEdges.Boundary.odd_or_split,
      ``ThreeEdges.Boundary.odd_contact, ``ThreeEdges.Boundary.block_collision,
      ``ThreeEdges.Boundary.four_singles, ``ThreeEdges.Boundary.repeat_clique, ``ThreeEdges.Boundary.six,
      ``ThreeEdges.Palette.brooks, ``ThreeEdges.Palette.degree_product,
      ``ThreeEdges.Support.Policy.best_paint, ``ThreeEdges.Support.Policy.BestPaint.locate,
      ``ThreeEdges.Support.Policy.BestPaint.release, ``ThreeEdges.Support.Policy.Offer.all_pairs,
      ``ThreeEdges.Support.Policy.Offer.same_list, ``ThreeEdges.Support.Policy.Offer.usable,
      ``ThreeEdges.Palette.common_block, ``ThreeEdges.Palette.Alternatives.gain,
      ``ThreeEdges.Palette.Alternatives.rank, ``ThreeEdges.Support.Policy.BestPaint.pack,
      ``ThreeEdges.Support.Policy.BestPaint.separate, ``ThreeEdges.Support.Policy.Packed.unique,
      ``ThreeEdges.Support.Policy.Packed.clear, ``ThreeEdges.Support.Policy.Packed.independent,
      ``ThreeEdges.Support.Policy.Packed.distance, ``ThreeEdges.Support.Policy.Packed.disjoint_rows,
      ``ThreeEdges.Support.Policy.Offer.throughout, ``ThreeEdges.Support.Policy.ShortClique.change,
      ``ThreeEdges.Palette.stalled, ``ThreeEdges.Palette.Pairing.repair,
      ``ThreeEdges.Support.Policy.Offer.three, ``ThreeEdges.Support.Policy.Offer.test,
      ``ThreeEdges.Support.Policy.Offer.Test.degree, ``ThreeEdges.Support.Policy.Offer.Test.separate,
      ``ThreeEdges.Support.Policy.Offer.Test.contact, ``ThreeEdges.Support.Policy.Offer.Test.one_other,
      ``ThreeEdges.Support.Policy.Offer.restore_tests, ``ThreeEdges.Support.Policy.Offer.Test.obstruction,
      ``ThreeEdges.Support.Policy.Offer.restore_shared, ``ThreeEdges.Support.Policy.Offer.Test.with_shared,
      ``ThreeEdges.Support.Policy.Offer.Between.only, ``ThreeEdges.Support.Policy.Offer.Between.same_pair,
      ``ThreeEdges.Support.Policy.Offer.Shared.unique, ``ThreeEdges.Support.Policy.Offer.shared_row,
      ``ThreeEdges.Forest.one_veto, ``ThreeEdges.Forest.cover_veto, ``ThreeEdges.Forest.savings,
      ``ThreeEdges.Forest.unique_saving, ``ThreeEdges.Forest.rigid,
      ``ThreeEdges.Forest.solve, ``ThreeEdges.Forest.Budget.fits, ``ThreeEdges.Forest.Budget.colour,
      ``ThreeEdges.Forest.Data.start, ``ThreeEdges.Forest.Best.second, ``ThreeEdges.Forest.Marked.add,
      ``ThreeEdges.Forest.Data.colour, ``ThreeEdges.Forest.six_contacts, ``ThreeEdges.Forest.obstruction,
      ``ThreeEdges.Forest.double_contacts, ``ThreeEdges.Forest.rows_or_centre,
      ``ThreeEdges.Forest.centre_triangle, ``ThreeEdges.Forest.full_triangle,
      ``ThreeEdges.Forest.repeated_triangle, ``ThreeEdges.Slots.wide_of_length, ``ThreeEdges.Slots.cycle_packing,
      ``ThreeEdges.Slots.cycle_balance, ``ThreeEdges.Slots.long_cycles,
      ``ThreeEdges.Slots.cover_keep, ``ThreeEdges.Slots.Tests.recolour, ``ThreeEdges.Slots.one_side,
      ``ThreeEdges.Slots.cycle_plan, ``ThreeEdges.Slots.mixed_toll, ``ThreeEdges.Slots.mixed_count,
      ``ThreeEdges.Slots.peel, ``ThreeEdges.Slots.extend_requests, ``ThreeEdges.Slots.tree_expansion,
      ``ThreeEdges.Slots.tree_toll, ``ThreeEdges.Slots.tree_count, ``ThreeEdges.Slots.packed_count,
      ``ThreeEdges.Slots.Five.two_out, ``ThreeEdges.Slots.Fork.missing, ``ThreeEdges.Slots.Fork.overlap,
      ``ThreeEdges.Slots.Fork.together, ``ThreeEdges.Slots.Fork.repair, ``ThreeEdges.Slots.cover,
      ``ThreeEdges.Slots.Layout.choose, ``ThreeEdges.Slots.Layout.solve, ``ThreeEdges.Slots.groups,
      ``ThreeEdges.Slots.mix_bundles, ``ThreeEdges.Slots.partners, ``ThreeEdges.Slots.two_tails,
      ``ThreeEdges.Slots.colour_mixed, ``ThreeEdges.Slots.mix_pairs, ``ThreeEdges.Slots.many_ports, ``ThreeEdges.Slots.obstruction,
      ``ThreeEdges.Slots.cycles, ``ThreeEdges.Slots.with_fours,
      ``ThreeEdges.Slots.outside, ``ThreeEdges.Slots.Five.openAt, ``ThreeEdges.Slots.Swing.region,
      ``ThreeEdges.Slots.open_fives, ``ThreeEdges.Slots.Layout.split_paths, ``ThreeEdges.Slots.redirect,
      ``ThreeEdges.Slots.Booking.aim, ``ThreeEdges.Slots.Booking.colour, ``ThreeEdges.Slots.rigid,
      ``ThreeEdges.Slots.weighted, ``ThreeEdges.Slots.mix, ``ThreeEdges.Slots.cancel, ``ThreeEdges.Slots.forest,
      ``ThreeEdges.Slots.three_or_agree, ``ThreeEdges.Slots.four_or_agree, ``ThreeEdges.Slots.Five.trapped, ``ThreeEdges.Slots.brooks, ``ThreeEdges.Slots.Swing.broken,
      ``ThreeEdges.Slots.Swing.avoids, ``ThreeEdges.Slots.Swing.successor, ``ThreeEdges.Slots.advance,
      ``ThreeEdges.Slots.colour, ``ThreeEdges.Slots.Layout.mobile, ``ThreeEdges.Slots.Layout.satisfy,
      ``ThreeEdges.Slots.round_rows, ``ThreeEdges.Slots.reserve, ``ThreeEdges.Slots.compare_rows,
      ``ThreeEdges.Slots.colour_rows_with, ``ThreeEdges.Slots.three_rows, ``ThreeEdges.Slots.four_rows,
      ``ThreeEdges.Slots.missing, ``ThreeEdges.Slots.missing_four, ``ThreeEdges.Fours.high_ceiling,
      ``ThreeEdges.Rotate.efficient, ``ThreeEdges.Rotate.contact_budget, ``ThreeEdges.Rotate.extend_picks,
      ``ThreeEdges.Rotate.room, ``ThreeEdges.Rotate.pressure, ``ThreeEdges.Rotate.rigid,
      ``ThreeEdges.Rotate.local_bound, ``ThreeEdges.Rotate.Hard.witness, ``ThreeEdges.Rotate.concentration,
      ``ThreeEdges.Rotate.many_singles, ``ThreeEdges.Rotate.book_of_concentration, ``ThreeEdges.Rotate.reset_four,
      ``ThreeEdges.Rotate.balanced, ``ThreeEdges.Rotate.automatic, ``ThreeEdges.Rotate.two_uses,
      ``ThreeEdges.Rotate.balanced_rows, ``ThreeEdges.Rotate.six_entries, ``ThreeEdges.Rotate.size_pick,
      ``ThreeEdges.Rotate.no_majority, ``ThreeEdges.Rotate.majority, ``ThreeEdges.Rotate.book_of_majority,
      ``ThreeEdges.Rotate.thin, ``ThreeEdges.Rotate.odd_colouring,
      ``ThreeEdges.Rotate.four_requests, ``ThreeEdges.Rotate.colour, ``ThreeEdges.Rotate.common,
      ``ThreeEdges.Rotate.cancel_pair, ``ThreeEdges.Rotate.two_pairs, ``ThreeEdges.Rotate.plan_demand,
      ``ThreeEdges.Rotate.colour_plans, ``ThreeEdges.Rotate.missing_plan, ``ThreeEdges.Rotate.Full.pin_one,
      ``ThreeEdges.Rotate.avoid, ``ThreeEdges.Rotate.onto, ``ThreeEdges.Rotate.solve,
      ``ThreeEdges.Rotate.mixed, ``ThreeEdges.Rotate.circuit, ``ThreeEdges.Rotate.mixed_plans,
      ``ThreeEdges.Rotate.dependence, ``ThreeEdges.Rotate.book_of_dependence,
      ``ThreeEdges.Arrows.stars, ``ThreeEdges.Arrows.patterns, ``ThreeEdges.Borrow.columns,
      ``ThreeEdges.Arrows.free_class, ``ThreeEdges.Borrow.repair, ``ThreeEdges.Borrow.almost,
      ``ThreeEdges.Borrow.collapse, ``ThreeEdges.Borrow.colour_shared, ``ThreeEdges.Borrow.colour_cover,
      ``ThreeEdges.Borrow.one_short, ``ThreeEdges.Borrow.two_short, ``ThreeEdges.Borrow.peak_exists,
      ``ThreeEdges.Borrow.Peak.private_le, ``ThreeEdges.Borrow.Peak.outside, ``ThreeEdges.Borrow.Peak.reserve,
      ``ThreeEdges.Borrow.Peak.localize, ``ThreeEdges.Borrow.no_group, ``ThreeEdges.Borrow.reselect,
      ``ThreeEdges.Borrow.exact_cover, ``ThreeEdges.Borrow.patch, ``ThreeEdges.Borrow.shared_shortage,
      ``ThreeEdges.Arrows.obstruction, ``ThreeEdges.Arrows.agreements,
      ``ThreeEdges.Arrows.Trap.permutes, ``ThreeEdges.Arrows.companions, ``ThreeEdges.Arrows.two_survive,
      ``ThreeEdges.Arrows.square, ``ThreeEdges.Arrows.repeat_all, ``ThreeEdges.Arrows.two_arrows,
      ``ThreeEdges.Arrows.paired, ``ThreeEdges.Arrows.row_hall, ``ThreeEdges.Arrows.row_load,
      ``ThreeEdges.Arrows.shortage, ``ThreeEdges.Arrows.book_of_shortage,
      ``ThreeEdges.Arrows.colour, ``ThreeEdges.Arrows.aim, ``ThreeEdges.Arrows.reserve,
      ``ThreeEdges.Arrows.suppress, ``ThreeEdges.Arrows.no_cycles, ``ThreeEdges.Arrows.no_mixture,
      ``ThreeEdges.Arrows.book_of_remaining,
      ``ThreeEdges.Flow.split, ``ThreeEdges.Bits.allocate, ``ThreeEdges.Bits.ordered,
      ``ThreeEdges.Bits.colour_contacts, ``ThreeEdges.Bits.two_exceptions,
      ``ThreeEdges.Bits.mixed_triangles, ``ThreeEdges.Bits.freeze, ``ThreeEdges.Bits.switches, ``ThreeEdges.Bits.simultaneous,
      ``ThreeEdges.Bits.request, ``ThreeEdges.Bits.with_slack, ``ThreeEdges.Bits.colour,
      ``ThreeEdges.Bits.edges_and_cycles, ``ThreeEdges.Bits.triangle_contacts,
      ``ThreeEdges.Bits.six_missing, ``ThreeEdges.Bits.book_of_balance,
      ``ThreeEdges.Fours.FourTree.constant, ``ThreeEdges.Fours.choose,
      ``ThreeEdges.Repair.colour, ``ThreeEdges.Fours.exposed, ``ThreeEdges.Fours.missing,
      ``ThreeEdges.Fours.covered_tree, ``ThreeEdges.Fours.sparse_at_high,
      ``ThreeEdges.Fours.excess, ``ThreeEdges.Fours.cover_excess, ``ThreeEdges.Fours.book_of_remainder,
      ``ThreeEdges.LowCuts.weighted, ``ThreeEdges.LowCuts.mixed, ``ThreeEdges.LowCuts.tight,
      ``ThreeEdges.Cut.critical, ``ThreeEdges.Cut.balance, ``ThreeEdges.Cut.five_across,
      ``ThreeEdges.Cut.book_of_reduced, ``ThreeEdges.book_of_core, ``ThreeEdges.CoreBalance.extend,
      ``BK9.V3.Partition.two_low_cut, ``ThreeEdges.Support.Policy.selection,
      ``BK9.V3.FiveOreOn.peel_splits, ``ThreeEdges.Support.Policy.ore_nine,
      ``ThreeEdges.Support.Policy.no_ore_minimum,
      ``ThreeEdges.Support.Policy.Trial.sees, ``ThreeEdges.Support.Policy.Departure.persists,
      ``ThreeEdges.Support.Policy.Departure.high_target,
      ``ThreeEdges.Support.Policy.Domain.four_return, ``ThreeEdges.Support.Policy.sink_projection,
      ``ThreeEdges.Support.Policy.smaller_needs_new_fixed, ``ThreeEdges.Support.Policy.artificial_missing,
      ``ThreeEdges.Support.Policy.artificial_descent, ``ThreeEdges.Support.Policy.fixed_antichain,
      ``ThreeEdges.Support.Policy.Domain.off_colours, ``ThreeEdges.Support.Policy.four_free,
      ``ThreeEdges.Support.Policy.no_endpoint_repair, ``ThreeEdges.Support.Policy.endpoint_lift,
      ``ThreeEdges.TwoExits.Example12.three, ``ThreeEdges.TwoExits.marks,
      ``ThreeEdges.Switch.separate_low, ``ThreeEdges.TwoExits.PairCore.nonOre,
      ``ThreeEdges.Support.Policy.matching_return, ``ThreeEdges.Support.Policy.Departure.fixed_regions,
      ``ThreeEdges.Support.Policy.Departure.fixed_targets, ``ThreeEdges.TwoExits.Obstruction.nonOre,
      ``ThreeEdges.Support.Policy.Departure.other_target, ``ThreeEdges.Return.two_cuts] do
    let (_, used) := (visit env root).run {}
    for n in density do
      if used.contains n then throwError "Unexpected dependency of {root} on {n}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom of {root}: {ax}"
    logInfo m!"{root} avoids critical density"
  let first := [``BK9.V3.CriticalOn.ore_iff, ``BK9.V3.Partition.joint_exists, ``BK9.V3.Partition.Joint.start_separation,
    ``BK9.V3.Partition.Joint.witness_ore]
  let second := [``ThreeEdges.book_of_core, ``ThreeEdges.core_balance,
    ``BK9.V3.FiveOreOn.peel_splits, ``ThreeEdges.Holds.avoid, ``ThreeEdges.Support.System.separate,
    ``ThreeEdges.Support.Policy.rules, ``ThreeEdges.Support.Policy.Report.choices,
    ``ThreeEdges.separation, ``ThreeEdges.Board.separate,
    ``ThreeEdges.Support.Policy.four_marks, ``ThreeEdges.Return.two_cuts,
    ``ThreeEdges.TwoExits.avoids, ``ThreeEdges.Support.Policy.Paint.colour,
    ``ThreeEdges.Census.slack, ``ThreeEdges.Support.Policy.no_ore_minimum]
  for (root, required, excluded) in [(``BK9.borodin_kostochka, first, second),
      (``ThreeEdges.book, second, first)] do
    let (_, seen) := (visit env root).run {}
    for n in shared ++ required do
      unless seen.contains n do throwError "Missing dependency of {root}: {n}"
      logInfo m!"{root} uses {n}"
    for n in excluded do
      if seen.contains n then throwError "Unexpected dependency of {root}: {n}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom of {root}: {ax}"

#print axioms BK9.V3.CriticalOn.density_cut
#print axioms BK9.borodin_kostochka
#print axioms ThreeEdges.book
