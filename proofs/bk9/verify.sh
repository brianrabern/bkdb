#!/usr/bin/env bash
# Build the proof locally, check the public types, then replay the exported terms.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake build
lake env lean Audit.lean

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env leanexport BorodinKostochka -- \
  BK9.borodin_kostochka_nine BK9.borodin_kostochka_nine_finite \
  BK9.nine_clique_of_chromaticNumber > "$tmp/theorems.jsonl"

cat > "$tmp/nanoda.json" <<'JSON'
{
  "export_file_path": "theorems.jsonl",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 2,
  "pp_declars": ["BK9.borodin_kostochka_nine", "BK9.borodin_kostochka_nine_finite", "BK9.nine_clique_of_chromaticNumber"],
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
