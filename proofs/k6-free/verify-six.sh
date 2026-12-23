#!/usr/bin/env bash
# Check both theorem statements, including all transitive dependencies.
set -euo pipefail
cd "$(dirname "$0")"
lake build Six
lake env lean SixAudit.lean

# Keep the large export and checker configuration outside the source tree.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env leanexport Six -- \
  BK9.Six.expansion \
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
    "BK9.Six.expansion",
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
