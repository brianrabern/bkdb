#!/bin/sh
# Compile the Lean files of this folder and print the axioms of the main theorems.
# Usage: sh research/club-k6-lean/check.sh            (uses `lean` on PATH; core Lean 4 only, no Mathlib, no lake project)
#        LEAN=/path/to/lean sh research/club-k6-lean/check.sh
LEAN=${LEAN:-lean}; here=$(cd "$(dirname "$0")" && pwd); tmp=$(mktemp -d); rc=0; mkdir "$tmp/BK"
cp "$here"/BK/*.lean "$tmp/BK/"
printf '\n#print axioms BK.lemma_6a\n#print axioms BK.extend_colouring\n#print axioms BK.assemble\n' > "$tmp/ax_Lemma6a"
printf '\n#print axioms BK.extend_two_blocks\n#print axioms BK.extend_le_two\n#print axioms BK.extend_le_one\n' > "$tmp/ax_Static"
printf '\n#print axioms BK.k6_of_bk9\n' > "$tmp/ax_K6Statement"
printf '\n#print axioms BK.Enum.emb_of_cnt_le\n#print axioms BK.Enum.cnt_le_of_emb\n#print axioms BK.Enum.dfin\n#print axioms BK.exists_isMin\n#print axioms BK.glue8\n#print axioms BK.start_fits\n' > "$tmp/ax_Partition"
printf '\n#print axioms BK.virtual_move0\n#print axioms BK.virtual_move1\n#print axioms BK.triangle_exch_b\n#print axioms BK.nbr_le_two_0\n#print axioms BK.nbr_le_two_1\n#print axioms BK.nbr_le_one_b\n#print axioms BK.pb_nbrs_two_0\n#print axioms BK.pb_nbrs_two_1\n' > "$tmp/ax_Exchange"
printf '\n#print axioms BK.View.join\n#print axioms BK.View.pair\n#print axioms BK.View.six_Sb\n#print axioms BK.lemma_S\n#print axioms BK.lemma_S'"'"'\n#print axioms BK.lemma_K\n#print axioms BK.lemma_X\n#print axioms BK.lemma_D4\n#print axioms BK.Graph.hasClique_of_isK6\n' > "$tmp/ax_Witness"
printf '\n#print axioms BK.noCol9\n' > "$tmp/ax_WitnessSanity"
printf '\n#print axioms BK.Hist.club_after\n#print axioms BK.Hist.lemma_S\n#print axioms BK.Hist.lemma_S_consec\n#print axioms BK.Hist.lemma_S'"'"'\n#print axioms BK.Hist.lemma_X\n#print axioms BK.Hist.lemma_K\n#print axioms BK.Hist.prop_III\n' > "$tmp/ax_History"
printf '\n#print axioms BK.hist9\n' > "$tmp/ax_HistorySanity"
printf '\n#print axioms BK.critical\n#print axioms BK.Walk.extend\n#print axioms BK.walk0\n#print axioms BK.too_long\n' > "$tmp/ax_Walk"
printf '\n#print axioms BK.chain\n#print axioms BK.brooks3\n' > "$tmp/ax_Brooks"
printf '\n#print axioms BK.reg\n#print axioms BK.crit_of\n#print axioms BK.k4\n#print axioms BK.shape_of\n' > "$tmp/ax_Lemma4"
printf '\n#print axioms BK.rot\n#print axioms BK.fit_K4\n#print axioms BK.fit_cycle\n#print axioms BK.move_choice\n#print axioms BK.Run.move_exists\n' > "$tmp/ax_Move"
printf '\n#print axioms BK.Hist.loc_after\n#print axioms BK.Hist.club_not_act\n#print axioms BK.Hist.club_before\n#print axioms BK.Hist.k4_of_send\n#print axioms BK.Hist.club_step\n#print axioms BK.Hist.club_absorb\n#print axioms BK.Hist.club_persist\n#print axioms BK.Hist.arrival\n' > "$tmp/ax_Dynamics"
printf '\n#print axioms BK.Hist.witness_structure\n#print axioms BK.Hist.witness_K6\n#print axioms BK.Hist.witness_K6'"'"'\n#print axioms BK.Hist.sender_idle_or_once\n' > "$tmp/ax_Sender"
"$LEAN" --version
cd "$tmp" || exit 1
for f in Lemma6a Static K6Statement Exchange Partition Witness WitnessSanity History Dynamics Sender HistorySanity Walk Move Brooks Lemma4; do        # later files import earlier ones: their .olean come first
  cat "ax_$f" >> "BK/$f.lean"
  LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$tmp" "$LEAN" -o "BK/$f.olean" "BK/$f.lean" > "$f.out" 2>&1; e=$?
  n=$(grep -c "error" "$f.out"); s=$(grep -c "sorry" "$f.out")
  echo "$f.lean: exit $e, errors $n, sorry $s"; grep "depends on axioms\|does not depend" "$f.out"
  [ "$e" = 0 ] && [ "$n" = 0 ] && [ "$s" = 0 ] || rc=1
done
cd /; rm -rf "$tmp"; [ $rc = 0 ] && echo "ALL CHECKED" || echo "FAILED"; exit $rc
