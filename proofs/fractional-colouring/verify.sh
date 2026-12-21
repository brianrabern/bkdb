#!/usr/bin/env bash
# Build the local sources, check the public types, then replay the exported terms.
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean Audit.lean

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env leanexport Fractional -- \
  FractionalNine.fractional_nine \
  FractionalNine.fractional_separated \
  FractionalNine.witness_block \
  FractionalNine.fourCliqueLaw \
  FractionalNine.IT.starLemma \
  FractionalNine.IT.weightedIT \
  FractionalNine.law_of_weight \
  FractionalNine.weightedReed \
  FractionalNine.rankLaw \
  FractionalNine.complete \
  FractionalNine.ordering \
  FractionalNine.tail_lower > "$tmp/theorems.jsonl"

cat > "$tmp/nanoda.json" <<'JSON'
{
  "export_file_path": "theorems.jsonl",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 2,
  "pp_declars": ["FractionalNine.fractional_nine", "FractionalNine.fractional_separated"],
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
