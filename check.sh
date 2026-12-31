#!/bin/bash
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# check.sh CERT [JOBS] -- verifies a certificate from scratch against its claim file CERT.claim (same name, .claim for
# .txt): builds the programs, regenerates the window list of the claim's family and the local list J with nauty,
# checks the overflow bound, scores every window exactly (each total in the claim's window set must be < 0), checks
# every local inequality (each sum must be >= 0), tests the sampling identity at the certificate's host order (and a
# mutant that must fail), and runs a negative control.
#
# The claim file (one "key value" per line):
#   family eq6 | ge6 | eq656 | ge656 | ge5 | eq5 | ge7 | eq7
#                           eq6: graphs with no regular induced subgraph on exactly 6 vertices; ge6: on 6 or more;
#                           eq656: eq6 graphs with no K5 (one orientation, second local pool "poolc");
#                           ge5 / eq5: none on 5 or more / on exactly 5 vertices (squares only: every pool weight
#                           must be 0, so no local list J and no local check)
#                           ge7: none on 7 or more (squares only, as ge5); its certificate may have cap lines, whose
#                           values are recomputed from scratch (scripts/check_caps.sh, bin/poolext)
#                           eq7: none on exactly 7 (as ge7; the cap values follow from Ramsey numbers,
#                           scripts/caps_ramsey.py)
#                           ge656: ge6 graphs with no K5 (one orientation, squares only; cap values recomputed from
#                           scratch with bin/geext)
#   windows all | noK3C4 | noC7 | no8
#                           the windows whose totals must be negative: all, or (eq6) those with no induced K3+C4 or
#                           its complement / no induced C7 or its complement / no regular induced 8-vertex subgraph
#                           (bin/regtypes classify); the claim is then that every host contains such a subgraph
#   deg none | a b          the certificate's degree line "deg a b L" (hosts with every degree in [a, b]); none = no line
#   sha256 <SHA-256 of CERT>   (older claim files: md5 <MD5 of CERT> instead)
#   statement <text>        printed when every check passes
# Negative control: with a degree line, the certificate without it must leave some claimed window >= 0 (first 20,000);
# for eq656 / ge656 / ge5 / eq5 / ge7 / eq7, the certificate scored with host order 26 / 19 / 16 / 20 / 29 / 70, where
# such graphs exist (METHOD.md), must; otherwise, with cap lines, the certificate without them must; otherwise, with rooted3 squares, the certificate without them
# must; otherwise, for eq6 / ge6 with windows all, the certificate scored with host order 27 / 20, where such graphs
# exist, must; otherwise skipped (logged).
# JOBS: parallel score9 processes (default 4). nauty: $NAUTY (directory with geng, labelg, complg) or PATH.
# Log: check_<cert>_<YYYYMMDD_HHMMSS>.log beside this script; exit 0 = PASS. Its folder work_<cert>_<time> (up to 200 MB)
# is deleted after a PASS, kept after a failure or with KEEP_WORK=1.
set -u
# macOS: no sha256sum / md5sum before macOS 13 or so, and wc pads its counts with spaces
command -v sha256sum > /dev/null || sha256sum() { shasum -a 256; }
command -v md5sum > /dev/null || md5sum() { md5 -q; }
wc() { command wc "$@" | tr -d ' '; }
D=$(cd "$(dirname "$0")" && pwd); C=${1:?certificate}; C=$(cd "$(dirname "$C")" && pwd)/$(basename "$C"); J=${2:-4}
B=$(basename "$C" .txt); TS=$(date +%Y%m%d_%H%M%S); LOG=$D/check_${B}_$TS.log; W=$D/work_${B}_$TS
CL=${C%.txt}.claim
mkdir -p "$W"
say() { while IFS= read -r l; do printf '[%s] %s\n' "$(date '+%F %T')" "$l"; done | tee -a "$LOG"; }
fail=0; bad() { echo "FAIL: $*" | say; fail=1; }
stop() { echo "STOP: $*" | say; echo "CHECK FAILED" | say; exit 1; }
echo "check.sh $C (jobs $J); sha256 $(sha256sum < "$C" | cut -c1-64)" | say
[ -f "$CL" ] || stop "no claim file $CL"
key() { awk -v k="$1" '$1 == k {sub(/^[^ ]+ /, ""); print; exit}' "$CL"; }
FAM=$(key family); WIN=$(key windows); DEG=$(key deg); SH=$(key sha256); MD=$(key md5); ST=$(key statement)
echo "claim: family $FAM, windows $WIN, deg $DEG" | say
NOLOC=0; CTLN=0   # NOLOC: squares-only family (no J, every pool weight 0); CTLN: control host order (0 = none)
case "$FAM" in eq6) NW=95902; WL=windows.g6 ;; ge6) NW=94293; WL=windows_ge6.g6 ;;
  eq656) NW=168680; WL=windows_eq656.g6; CTLN=26 ;;
  ge5) NW=33156; WL=windows_ge5.g6; NOLOC=1; CTLN=16 ;; eq5) NW=47449; WL=windows_eq5.g6; NOLOC=1; CTLN=20 ;;
  ge7) NW=134476; WL=windows_ge7.g6; NOLOC=1; CTLN=29 ;; eq7) NW=134841; WL=windows_eq7.g6; NOLOC=1; CTLN=70 ;;
  ge656) NW=165591; WL=windows_ge656.g6; NOLOC=1; CTLN=19 ;;
  *) stop "family '$FAM'" ;; esac
case "$WIN" in all) ;; noK3C4|noC7|no8) [ "$FAM" = eq6 ] || stop "windows $WIN needs family eq6" ;; *) stop "windows '$WIN'" ;; esac
if [ -n "$SH" ]; then [ "$(sha256sum < "$C" | cut -c1-64)" = "$SH" ] || stop "certificate SHA-256 differs from the claim file"
elif [ -n "$MD" ]; then [ "$(md5sum < "$C" | cut -c1-32)" = "$MD" ] || stop "certificate MD5 differs from the claim file"
else stop "the claim file has neither a sha256 nor an md5 line"; fi
for t in geng labelg complg; do command -v "${NAUTY:+$NAUTY/}$t" > /dev/null || stop "nauty's $t not found: set NAUTY to its directory"; done
make -C "$D" -s 2>&1 | say; [ "${PIPESTATUS[0]}" -eq 0 ] || stop "the programs did not compile"   # never go on with old programs
n=$(head -n 1 "$C" | cut -d' ' -f1); echo "host order n = $n" | say
# 0. the degree line against the claim
nd=$(grep -c '^deg ' "$C")
if [ "$DEG" = none ]; then
  [ "$nd" -eq 0 ] || bad "the claim has no degree range but the certificate has a deg line"
else
  set -- $DEG; da=$1; db=$2
  [ "$nd" -eq 1 ] || bad "the claim has a degree range but the certificate has $nd deg lines"
  dl=$(grep '^deg ' "$C")
  echo "$dl" | awk -v a="$da" -v b="$db" -v n="$n" '{exit !($2 == a && $3 == b && NF == 4 && $4 ~ /^[0-9]+$/ && a + b == n - 1)}' \
    && echo "degree line: $dl (hosts with every degree in [$da, $db]; a + b = n - 1; weight >= 0)" | say \
    || bad "degree line '$dl' does not match the claim [$da, $db] with a + b = n - 1"
fi
grep -v '^deg ' "$C" > "$W/nodeg.txt"
# 1. the lists, from scratch
bash "$D/scripts/make_windows.sh" "$W/$WL" "$FAM" 2>&1 | say
LISTS="$WL J_pair.g6"
if [ $NOLOC -eq 0 ]; then
  bash "$D/scripts/make_J.sh" "$W/J_pair.g6" "$W/J_triple.g6" 2>&1 | say
  [ "$(wc -l < "$W/J_pair.g6")" -eq 574333 ] || bad "J count (expected 574,333)"
else LISTS=$WL; echo "family $FAM: squares only, no local list J" | say; fi
[ "$(wc -l < "$W/$WL")" -eq "$NW" ] || bad "window count (expected $NW)"
for f in $LISTS; do
  h=$(LC_ALL=C sort "$W/$f" | sha256sum | cut -c1-64); e=$(awk -v f=$f '$2 == f {print $1}' "$D/expected/lists.sha256")
  [ "$h" = "$e" ] && echo "$f: sha256 of the sorted list matches expected/lists.sha256" | say || bad "$f sha256 $h"
done
# 2. overflow bound
python3 -I "$D/scripts/bound.py" "$C" 2>&1 | say; [ "${PIPESTATUS[0]}" -eq 0 ] || bad "overflow bound"
# 3. the claimed windows: 1 = must be negative (sel.txt, one line per window, list order)
if [ "$WIN" = all ]; then awk '{print 1}' "$W/$WL" > "$W/sel.txt"
else
  "$D/bin/regtypes" classify < "$W/$WL" > "$W/classes.txt"
  case "$WIN" in   # columns: g6 r7 r8 r9 C7 K3C4 cC7 cK3C4
    noK3C4) awk '{print ($6 + $8 == 0) ? 1 : 0}' "$W/classes.txt" > "$W/sel.txt" ;;
    noC7) awk '{print ($5 + $7 == 0) ? 1 : 0}' "$W/classes.txt" > "$W/sel.txt" ;;
    no8) awk '{print ($3 == 0) ? 1 : 0}' "$W/classes.txt" > "$W/sel.txt" ;;
  esac
fi
ns=$(awk '$1 == 1' "$W/sel.txt" | wc -l); echo "claimed windows ($WIN): $ns of $NW" | say
# 4. every claimed window total < 0 (score9 lines: chunk index, total, ...; in list order)
per=$(( (NW + J - 1) / J )); split -l "$per" -a 2 "$W/$WL" "$W/part_"
for p in "$W"/part_??; do ( CG9_FAMILY=$FAM "$D/bin/score9" "$C" < "$p" > "$p.out" 2> "$p.err"; echo $? > "$p.rc" ) & done; wait
for p in "$W"/part_??; do
  [ "$(cat "$p.rc")" = 0 ] || bad "score9 exit $(cat "$p.rc") on $(basename "$p"): $(tail -n 1 "$p.err")"; done
cat "$W"/part_??.out > "$W/totals.txt"; head -n 1 "$W/part_aa.err" | say
tot=$(wc -l < "$W/totals.txt")
paste -d' ' "$W/sel.txt" "$W/totals.txt" | awk '
  $1 == 1 {s++; if (substr($3, 1, 1) == "-") neg++; if (s == 1 || $3 + 0 > mx + 0) mx = $3}
  $1 == 0 {o++; if (substr($3, 1, 1) != "-") oge++}
  END {printf "score9: %d windows scored; claimed %d, negative %d, maximum total %s; other windows %d, of them >= 0: %d\n",
       NR, s, neg, mx, o, oge}' | say
neg=$(paste -d' ' "$W/sel.txt" "$W/totals.txt" | awk '$1 == 1 && substr($3, 1, 1) == "-"' | wc -l)
[ "$tot" -eq "$NW" ] && [ "$neg" -eq "$ns" ] || bad "not every claimed window total is negative"
# 5. every local inequality (the certificate without its degree line: local_check reads squares and pools only)
if [ $NOLOC -eq 0 ]; then
  CG9_FAMILY=$FAM "$D/bin/local_check" "$W/nodeg.txt" < "$W/J_pair.g6" 2>&1 | tail -n 3 | say
  tail -n 3 "$LOG" | grep -q 'PASS: every local inequality holds' || bad "local inequalities"
else   # squares only: no local terms (score9 refuses a nonzero pool weight too, except for ge656: this is the test for it)
  pz=$(awk '$1 == "pool" || $1 == "poolc" {for (i = 4; i <= NF; i++) if ($i != 0) nz++; n++} END {print n + 0, nz + 0}' "$C")
  set -- $pz
  [ "$1" -ge 1 ] && [ "$2" -eq 0 ] && echo "pool lines: $1, every weight 0 (squares only; no local inequalities to check)" | say \
    || bad "family $FAM needs every pool weight 0 ($1 pool lines, $2 nonzero weights)"
fi
# 5b. cap lines: each value B recomputed from scratch (ge7, ge656) or derived from Ramsey numbers (eq7)
ncap=$(awk '$1 == "cap"' "$C" | wc -l)
if [ "$ncap" -gt 0 ]; then
  case "$FAM" in
    ge7|ge656) bash "$D/scripts/check_caps.sh" "$C" "$W/caps" "$FAM" 2>&1 | say ;;
    eq7) python3 -I "$D/scripts/caps_ramsey.py" "$C" 2>&1 | say ;;
    *) bad "cap lines are not supported for family $FAM" ;;
  esac
  tail -n 1 "$LOG" | grep -q 'CAPS OK' || bad "cap values"
fi
# 6. the sampling identity at this n (exact), and its mutant control
"$D/bin/overlap36" "$n" 1 2>&1 | tail -n 1 | say; grep -q PASS <(tail -n 1 "$LOG") || bad "overlap identity at n = $n"
"$D/bin/overlap36_mutant" "$n" 1 2>&1 | tail -n 1 | sed 's/^/mutant (must FAIL): /' | say
tail -n 1 "$LOG" | grep -q FAIL || bad "the overlap mutant did not fail"
# 7. negative control on the first 20,000 claimed windows
paste -d' ' "$W/sel.txt" "$W/$WL" | awk '$1 == 1 {print $2}' | head -n 20000 > "$W/ctl_windows.g6"
r3=$(awk 'NR > 1 && $4 == "rooted3"' "$C" | wc -l)
if [ "$nd" -eq 0 ] && [ "$ncap" -eq 0 ] && [ "$CTLN" -eq 0 ] && [ "$r3" -eq 0 ] && [ "$WIN" = all ]; then
  case "$FAM" in eq6) CTLN=27 ;; ge6) CTLN=20 ;; esac   # orders at which such graphs exist (N_6 >= 28, N_{>=6} >= 21)
fi
if [ "$nd" -gt 0 ]; then
  CG9_FAMILY=$FAM "$D/bin/score9" "$W/nodeg.txt" < "$W/ctl_windows.g6" 2> /dev/null | awk 'substr($2, 1, 1) != "-"' | wc -l > "$W/control.n"
  echo "negative control (degree line removed, first 20,000 claimed windows): $(cat "$W/control.n") windows >= 0 (must be > 0)" | say
  [ "$(cat "$W/control.n")" -gt 0 ] || bad "negative control passed"
elif [ "$ncap" -gt 0 ] && [ "$CTLN" -eq 0 ]; then
  awk '$1 != "cap"' "$C" > "$W/control.txt"
  CG9_FAMILY=$FAM "$D/bin/score9" "$W/control.txt" < "$W/ctl_windows.g6" 2> /dev/null | awk 'substr($2, 1, 1) != "-"' | wc -l > "$W/control.n"
  echo "negative control ($ncap cap lines removed, first 20,000 claimed windows): $(cat "$W/control.n") windows >= 0 (must be > 0)" | say
  [ "$(cat "$W/control.n")" -gt 0 ] || bad "negative control passed"
elif [ "$CTLN" -gt 0 ]; then
  awk -v h="$CTLN" 'NR == 1 {$1 = h} {print}' "$C" > "$W/control.txt"
  CG9_FAMILY=$FAM "$D/bin/score9" "$W/control.txt" < "$W/ctl_windows.g6" 2> /dev/null | awk 'substr($2, 1, 1) != "-"' | wc -l > "$W/control.n"
  echo "negative control (host order $CTLN, first 20,000 claimed windows): $(cat "$W/control.n") windows >= 0 (must be > 0)" | say
  [ "$(cat "$W/control.n")" -gt 0 ] || bad "negative control passed"
elif [ "$r3" -gt 0 ]; then
  awk 'NR == 1 {next} $4 == "rooted3" {next} {print}' "$C" > "$W/body"; m=$(grep -vc '^pool' "$W/body")
  { echo "$n 9 $m"; cat "$W/body"; } > "$W/control.txt"
  CG9_FAMILY=$FAM "$D/bin/score9" "$W/control.txt" < "$W/ctl_windows.g6" 2> /dev/null | awk 'substr($2, 1, 1) != "-"' | wc -l > "$W/control.n"
  echo "negative control ($r3 rooted3 squares removed, first 20,000 claimed windows): $(cat "$W/control.n") windows >= 0 (must be > 0)" | say
  [ "$(cat "$W/control.n")" -gt 0 ] || bad "negative control passed"
else
  echo "negative control: skipped (no degree line and no rooted3 squares in this certificate)" | say
fi
if [ $fail -eq 0 ]; then echo "CERTIFICATE VERIFIED: $ST" | say
  [ "${KEEP_WORK:-0}" = 1 ] || rm -rf "$W"
else echo "CHECK FAILED" | say; fi
exit $fail
