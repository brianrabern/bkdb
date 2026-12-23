#!/bin/sh
# Compile the skeleton (research/club-k6-lean/BK/Skeleton.lean) and list what is still `sorry`.
# Usage: sh research/club-k6-lean/skeleton.sh      (LEAN=/path/to/lean to choose the binary)
LEAN=${LEAN:-lean}; here=$(cd "$(dirname "$0")" && pwd); tmp=$(mktemp -d); mkdir "$tmp/BK"
cp "$here"/BK/*.lean "$tmp/BK/"; cd "$tmp" || exit 1
for f in Lemma6a Static K6Statement Exchange Partition Witness History Dynamics Sender Walk Move; do
  LEAN_PATH="$tmp" "$LEAN" -o "BK/$f.olean" "BK/$f.lean" > "$f.out" 2>&1 || { echo "$f.lean does not compile"; exit 1; }
done
printf '\n#print axioms BK.critical\n#print axioms BK.partition\n#print axioms BK.Walk.extend\n#print axioms BK.too_long\n#print axioms BK.shuffle\n#print axioms BK.k6_at_nine\n' >> BK/Skeleton.lean
LEAN_PATH="$tmp" "$LEAN" -o BK/Skeleton.olean BK/Skeleton.lean > Skeleton.out 2>&1; e=$?
n=$(grep -c ": error" Skeleton.out)
echo "Skeleton.lean: exit $e, errors $n"
echo "still sorry:"
grep -B0 "declaration uses .sorry." Skeleton.out | sed 's/: warning.*//' | while IFS=: read -r file line col; do
  sed -n "${line}p" BK/Skeleton.lean | sed 's/^theorem \([A-Za-z_.0-9]*\).*/  \1/'
done
echo "axioms:"; grep "depends on axioms" Skeleton.out | sed "s/^/  /"
cd /; rm -rf "$tmp"
