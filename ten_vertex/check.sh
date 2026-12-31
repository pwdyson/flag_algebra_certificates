#!/bin/bash
# SPDX-FileCopyrightText: 2026-2027 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# check.sh NAME [JOBS] -- verifies a certificate on 10-vertex graphs from scratch: NAME.claim, NAME.cert, NAME.links8 and NAME.pair6 in this folder (README.md here says where to get the last three).
# Builds the programs, makes the list of admissible 9-vertex graphs and the local list J with nauty, checks the overflow bound of the 9-vertex part, scores all 9-vertex graphs exactly, checks every local inequality,
# then score10 adds the squares on 8 and on 6 roots and tests the total of every admissible 10-vertex graph. JOBS (default 4): processes. Needs about 5.5 GB of memory. NAUTY: nauty's source directory after make (nauty.h, nauty.a,
# gtools.o, geng, labelg, complg). Log: check_NAME_<time>.log here; last line CERTIFICATE VERIFIED or CHECK FAILED. The folder work_NAME_<time> is deleted after a pass, kept after a failure or with KEEP_WORK=1.
# Claim file, one "key value" per line: host N; sha256_cert, sha256_links8, sha256_pair6; labelled (number of labelled admissible 10-vertex graphs); control pair6 | none (pair6: without the squares on 6 roots some total must be >= 0); statement.
set -u; command -v sha256sum > /dev/null || sha256sum() { shasum -a 256; }; wc() { command wc "$@" | tr -d ' '; }
D=$(cd "$(dirname "$0")" && pwd); R=$(dirname "$D"); N=${1:?name}; J=${2:-4}; TS=$(date +%Y%m%d_%H%M%S); L=$D/check_${N}_$TS.log; W=$D/work_${N}_$TS; mkdir "$W" || exit 1
say() { while IFS= read -r l; do printf '[%s] %s\n' "$(date '+%F %T')" "$l"; done | tee -a "$L"; }; stop() { echo "STOP: $*" | say; echo "CHECK FAILED" | say; exit 1; }
key() { awk -v k="$1" '$1 == k {sub(/^[^ ]+ /, ""); print; exit}' "$D/$N.claim"; }
[ -f "$D/$N.claim" ] || stop "no claim file $N.claim"; H=$(key host); echo "check.sh $N (jobs $J): host $H" | say
for x in cert links8 pair6; do [ -f "$D/$N.$x" ] || stop "$N.$x is missing (see README.md)"; [ "$(sha256sum < "$D/$N.$x" | cut -c1-64)" = "$(key sha256_$x)" ] || stop "$N.$x: SHA-256 differs from the claim file"; [ "$(head -n 1 "$D/$N.$x" | cut -d' ' -f1)" = "$H" ] || stop "$N.$x: another host"; done
: "${NAUTY:?set NAUTY to the directory of nauty}"; for t in nauty.h nauty.a gtools.o geng labelg complg; do [ -e "$NAUTY/$t" ] || stop "$NAUTY/$t not found: NAUTY must be nauty's source directory after make"; done
make -C "$R" -s 2>&1 | say; [ "${PIPESTATUS[0]}" -eq 0 ] || stop "the programs did not compile"
${CC:-cc} -O3 -w -I"$NAUTY" -o "$W/score10" "$D/score10.c" "$NAUTY/gtools.o" "$NAUTY/nauty.a" 2>&1 | say; [ "${PIPESTATUS[0]}" -eq 0 ] || stop "score10.c did not compile"
bash "$R/scripts/make_windows.sh" "$W/windows.g6" eq6 > "$W/mw.out" 2>&1 & a=$!; bash "$R/scripts/make_J.sh" "$W/J_pair.g6" "$W/J_triple.g6" > "$W/mj.out" 2>&1 & b=$!; wait $a; wait $b; cat "$W/mw.out" "$W/mj.out" | say
for x in "windows.g6 95902" "J_pair.g6 574333"; do set -- $x; [ "$(wc -l < "$W/$1")" = "$2" ] || stop "$1: $2 graphs expected"; h=$(LC_ALL=C sort "$W/$1" | sha256sum | cut -c1-64); [ "$h" = "$(awk -v f="$1" '$2 == f {print $1}' "$R/expected/lists.sha256")" ] || stop "$1: SHA-256 of the sorted list"; echo "$1: $2 graphs, sha256 of the sorted list matches expected/lists.sha256" | say; done
python3 -I "$R/scripts/bound.py" "$D/$N.cert" 2>&1 | say; [ "${PIPESTATUS[0]}" -eq 0 ] || stop "overflow bound"
grep -q '^deg \|^cap ' "$D/$N.cert" && stop "degree or cap lines are not allowed here"
split -l $(( (95902 + J - 1) / J )) -a 2 "$W/windows.g6" "$W/part_"; for p in "$W"/part_??; do ( CG9_FAMILY=eq6 "$R/bin/score9" "$D/$N.cert" < "$p" > "$p.out" 2> "$p.err"; echo $? > "$p.rc" ) & done; wait
for p in "$W"/part_??; do [ "$(cat "$p.rc")" = 0 ] || stop "score9: $(tail -n 1 "$p.err")"; done; cat "$W"/part_??.out | awk '{print NR, $2}' > "$W/totals"; [ "$(wc -l < "$W/totals")" = 95902 ] || stop "score9: number of totals"; echo "score9: 95902 windows scored" | say
CG9_FAMILY=eq6 "$R/bin/local_check" "$D/$N.cert" < "$W/J_pair.g6" > "$W/local" 2>&1; r=$?; tail -n 2 "$W/local" | say; [ $r = 0 ] && grep -q 'PASS: every local inequality holds' "$W/local" || stop "local inequalities"
"$W/score10" "$W/windows.g6" "$W/totals" "$D/$N.links8" "$D/$N.pair6" -1 "$J" > "$W/s10" 2>&1; r=$?; say < "$W/s10"; [ $r = 0 ] && [ "$(grep -c 'totals >= 0: 0$' "$W/s10")" = "$J" ] && grep -q 'score10: PASS' "$W/s10" || stop "a total is >= 0"
[ "$(awk '/labelled/{sub(/.*labelled /, ""); s += $1} END{printf "%.0f", s}' "$W/s10")" = "$(key labelled)" ] || stop "number of labelled 10-vertex graphs"; echo "labelled admissible 10-vertex graphs: $(key labelled), as expected" | say
if [ "$(key control)" = pair6 ]; then "$W/score10" "$W/windows.g6" "$W/totals" "$D/$N.links8" - 0 50 > "$W/ctl" 2>&1; [ $? = 1 ] && grep -q 'totals >= 0: [1-9]' "$W/ctl" || stop "negative control"; echo "negative control: without the squares on 6 roots some totals are >= 0, as they should be" | say; fi
[ -n "${KEEP_WORK:-}" ] || rm -r "$W"; echo "CERTIFICATE VERIFIED: $(key statement)" | say
