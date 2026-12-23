#!/usr/bin/env bash
# Check the degree-six theorem statements, including all transitive dependencies.
set -euo pipefail
cd "$(dirname "$0")"
lake build Six
lake env lean SixAudit.lean

# Keep the large export and checker configuration outside the source tree.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env leanexport Six -- \
  BK9.Six.terminal \
  BK9.Six.Run.reentry \
  BK9.Six.Track.grow \
  BK9.Six.Terminal.alternate \
  BK9.Six.Terminal.critical \
  BK9.Six.Terminal.internal \
  BK9.Six.Terminal.cycle \
  BK9.Six.five_of_no_twinned_cycle \
  BK9.Six.five_of_no_six_square \
  BK9.Six.Run.first \
  BK9.Six.Active.exclude \
  BK9.Six.Run.drop \
  BK9.Six.Terminal.drop \
  BK9.Six.Terminal.joint \
  BK9.Six.JointCycle.domino \
  BK9.Six.five_of_no_joint_cycle \
  BK9.Six.five_of_no_tight_domino \
  BK9.Six.Run.locate \
  BK9.Six.trace_family \
  BK9.Six.Trace.split \
  BK9.Six.Trace.different \
  BK9.Six.Trace.four_roles \
  BK9.Six.Trace.no_third \
  BK9.Six.Trace.fork \
  BK9.Six.Fork.pattern \
  BK9.Six.Fork.chains \
  BK9.Six.Trace.contact \
  BK9.Six.Trace.separate \
  BK9.Six.Trace.first_departure \
  BK9.Six.Trace.final_contact \
  BK9.Six.Run.finish \
  BK9.Six.Trace.recut \
  BK9.Six.LowRun.freeze \
  BK9.Six.Trace.Final.freeze \
  BK9.Six.Trace.timing \
  BK9.Six.Trace.Final.arrival \
  BK9.Six.Trace.Final.promote \
  BK9.Six.Trace.Final.missing_disjoint \
  BK9.Six.Trace.common_unique \
  BK9.Six.Trace.Final.three_cycles \
  BK9.Six.Family.three_at \
  BK9.Six.Family.adjacent_centres \
  BK9.Six.five_of_independent_centres \
  BK9.Six.Trace.mate_apart \
  BK9.Six.Trace.Final.packing \
  BK9.Six.Family.packed \
  BK9.Six.five_of_no_adjacent_packings \
  BK9.Six.consecutive \
  BK9.Six.Reciprocal.end_role \
  BK9.Six.Reciprocal.overlap \
  BK9.Six.Reciprocal.second \
  BK9.Six.Reciprocal.double_contact \
  BK9.Six.Reciprocal.distinct_contacts \
  BK9.Six.Reciprocal.simultaneous \
  BK9.Six.Example150.witness \
  BK9.Six.Example19.witness \
  BK9.Six.forced_colour \
  BK9.Six.Family.unique \
  BK9.Six.Family.matching \
  BK9.Six.Family.two \
  BK9.Six.Family.twin_four \
  BK9.Six.Family.layer_sub \
  BK9.Six.five_of_bipartite_layer \
  BK9.Six.expansion \
  BK9.Six.local_cycles \
  BK9.Six.one_group \
  BK9.Six.private_bound \
  BK9.Six.five_of_no_close_cycles \
  BK9.Six.count_sixes \
  BK9.Six.Ledger.order \
  BK9.Six.counterexample_bounds \
  BK9.Six.five_of_at_most_ninety_three \
  BK9.Six.five_of_order_le_137 \
  BK9.Six.reduction > "$tmp/theorems.jsonl"

cat > "$tmp/nanoda.json" <<'JSON'
{
  "export_file_path": "theorems.jsonl",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 2,
  "pp_declars": [
    "BK9.Six.terminal",
    "BK9.Six.Run.reentry",
    "BK9.Six.Track.grow",
    "BK9.Six.Terminal.alternate",
    "BK9.Six.Terminal.critical",
    "BK9.Six.Terminal.internal",
    "BK9.Six.Terminal.cycle",
    "BK9.Six.five_of_no_twinned_cycle",
    "BK9.Six.five_of_no_six_square",
    "BK9.Six.Run.first",
    "BK9.Six.Active.exclude",
    "BK9.Six.Run.drop",
    "BK9.Six.Terminal.drop",
    "BK9.Six.Terminal.joint",
    "BK9.Six.JointCycle.domino",
    "BK9.Six.five_of_no_joint_cycle",
    "BK9.Six.five_of_no_tight_domino",
    "BK9.Six.Run.locate",
    "BK9.Six.trace_family",
    "BK9.Six.Trace.split",
    "BK9.Six.Trace.different",
    "BK9.Six.Trace.four_roles",
    "BK9.Six.Trace.no_third",
    "BK9.Six.Trace.fork",
    "BK9.Six.Fork.pattern",
    "BK9.Six.Fork.chains",
    "BK9.Six.Trace.contact",
    "BK9.Six.Trace.separate",
    "BK9.Six.Trace.first_departure",
    "BK9.Six.Trace.final_contact",
    "BK9.Six.Run.finish",
    "BK9.Six.Trace.recut",
    "BK9.Six.LowRun.freeze",
    "BK9.Six.Trace.Final.freeze",
    "BK9.Six.Trace.timing",
    "BK9.Six.Trace.Final.arrival",
    "BK9.Six.Trace.Final.promote",
    "BK9.Six.Trace.Final.missing_disjoint",
    "BK9.Six.Trace.common_unique",
    "BK9.Six.Trace.Final.three_cycles",
    "BK9.Six.Family.three_at",
    "BK9.Six.Family.adjacent_centres",
    "BK9.Six.five_of_independent_centres",
    "BK9.Six.Trace.mate_apart",
    "BK9.Six.Trace.Final.packing",
    "BK9.Six.Family.packed",
    "BK9.Six.five_of_no_adjacent_packings",
    "BK9.Six.consecutive",
    "BK9.Six.Reciprocal.end_role",
    "BK9.Six.Reciprocal.overlap",
    "BK9.Six.Reciprocal.second",
    "BK9.Six.Reciprocal.double_contact",
    "BK9.Six.Reciprocal.distinct_contacts",
    "BK9.Six.Reciprocal.simultaneous",
    "BK9.Six.Example150.witness",
    "BK9.Six.Example19.witness",
    "BK9.Six.forced_colour",
    "BK9.Six.Family.unique",
    "BK9.Six.Family.matching",
    "BK9.Six.Family.two",
    "BK9.Six.Family.twin_four",
    "BK9.Six.Family.layer_sub",
    "BK9.Six.five_of_bipartite_layer",
    "BK9.Six.expansion",
    "BK9.Six.local_cycles",
    "BK9.Six.one_group",
    "BK9.Six.private_bound",
    "BK9.Six.five_of_no_close_cycles",
    "BK9.Six.count_sixes",
    "BK9.Six.Ledger.order",
    "BK9.Six.counterexample_bounds",
    "BK9.Six.five_of_at_most_ninety_three",
    "BK9.Six.five_of_order_le_137",
    "BK9.Six.reduction"
  ],
  "pp_to_stdout": true,
  "pp_options": {"proofs": false, "width": 100},
  "print_success_message": true
}
JSON

bin="$(lean --print-prefix)/bin"
cd "$tmp"
"$bin/leanchecker" --from-export theorems.jsonl
"$bin/lean4lean" --import theorems.jsonl
"$bin/nanoda_bin" nanoda.json
echo "All three proof replays passed."
