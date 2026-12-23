#!/usr/bin/env bash
# Build the local sources, check the public types, then replay the exported terms.
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean Audit.lean

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env leanexport Independence -- \
  BK9.sharp_independence_gap BK9.independence_clique_degree BK9.gap_obstruction \
  BK9.gap_equality BK9.independence_gap_finite BK9.sharp_independence \
  BK9.independence_finite \
  BK9.independence_bound \
  BK9.Counterexample.card_le BK9.equality_example BK9.degree_eight_example > "$tmp/theorems.jsonl"

cat > "$tmp/nanoda.json" <<'JSON'
{
  "export_file_path": "theorems.jsonl",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 2,
  "pp_declars": ["BK9.sharp_independence_gap", "BK9.independence_clique_degree", "BK9.gap_obstruction", "BK9.sharp_independence", "BK9.independence_finite"],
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
