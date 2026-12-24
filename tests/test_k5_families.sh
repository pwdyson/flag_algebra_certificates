#!/bin/bash
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# test_k5_families.sh -- regression test for score9's families ge5 / eq5 and their window lists (2026-12-21).
# Fixtures (tests/data): s9_k5mix.txt = a 77-term certificate cut from cert_ge5_n17 (5 pair lines, every rooted3 /
# shape4 / tails line, its zero pools); s9_w_ge5.g6 = 20 ge5 windows (no regular induced subgraph on 5..9 vertices);
# s9_w_eq5only.g6 = 20 eq5 windows that are not ge5 windows (a regular induced subgraph on 6..9 vertices, none on 5);
# s9_k5_ge5.expected / s9_k5_eq5only.expected = score9 at the commit that added the families.
# Checks: (1) ge5 and eq5 totals on the ge5 windows equal the stored ones (and each other: same windows, same terms);
# (2) eq5 totals on the eq5-only windows equal the stored ones; (3) the regrouped totals equal the literal definition
# (all 9! orderings) on 2 windows of each kind; (4) ge5 refuses an eq5-only window, and both refuse the empty graph
# (an independent 5-set is 0-regular); (5) a nonzero pool weight is refused for both families; (6) with nauty:
# make_windows.sh ge5 / eq5 give 33,156 / 47,449 classes whose sorted lists match expected/lists.sha256.
# Usage: NAUTY=/path/to/nauty bash tests/test_k5_families.sh (6 is skipped without geng); ~1 min; exit 0 = pass.
set -u
command -v sha256sum > /dev/null || sha256sum() { shasum -a 256; }
D=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
NAUTY=${NAUTY:-}
make -C "$D" -s bin/score9 bin/regtypes || { echo "FAIL: build"; exit 1; }
S=$D/bin/score9; F=$D/tests/data; fail=0
ok() { echo "ok: $*"; }; no() { echo "FAIL: $*"; fail=1; }
CG9_FAMILY=ge5 "$S" "$F/s9_k5mix.txt" < "$F/s9_w_ge5.g6" > "$T/g" 2>/dev/null
CG9_FAMILY=eq5 "$S" "$F/s9_k5mix.txt" < "$F/s9_w_ge5.g6" > "$T/e" 2>/dev/null
cmp -s "$T/g" "$F/s9_k5_ge5.expected" && cmp -s "$T/e" "$T/g" \
  && ok "1. ge5 and eq5 totals on 20 ge5 windows = stored" || no "1. totals on the ge5 windows differ"
CG9_FAMILY=eq5 "$S" "$F/s9_k5mix.txt" < "$F/s9_w_eq5only.g6" > "$T/q" 2>/dev/null
cmp -s "$T/q" "$F/s9_k5_eq5only.expected" && ok "2. eq5 totals on 20 eq5-only windows = stored" || no "2. eq5-only totals differ"
head -n 2 "$F/s9_w_ge5.g6" > "$T/w1"; head -n 2 "$F/s9_w_eq5only.g6" > "$T/w2"
CG9_FAMILY=ge5 "$S" --literal "$F/s9_k5mix.txt" < "$T/w1" > "$T/l1" 2>/dev/null
CG9_FAMILY=eq5 "$S" --literal "$F/s9_k5mix.txt" < "$T/w2" > "$T/l2" 2>/dev/null
head -n 2 "$T/g" | cmp -s - "$T/l1" && head -n 2 "$T/q" | cmp -s - "$T/l2" \
  && ok "3. regrouped = literal (2 ge5 windows, 2 eq5-only windows)" || no "3. regrouped differs from literal"
head -n 1 "$F/s9_w_eq5only.g6" | CG9_FAMILY=ge5 "$S" "$F/s9_k5mix.txt" > /dev/null 2>&1 && no "4. ge5 accepted an eq5-only window" \
  || ok "4a. ge5 refuses a window with a regular induced 6..9-set"
r=0; for fam in ge5 eq5; do echo 'H??????' | CG9_FAMILY=$fam "$S" "$F/s9_k5mix.txt" > /dev/null 2>&1 && r=1; done
[ $r -eq 0 ] && ok "4b. ge5 and eq5 refuse the empty graph on 9 vertices" || no "4b. the empty graph was accepted"
awk '$1 == "pool" && $2 == 2 {$4 = 5} {print}' "$F/s9_k5mix.txt" > "$T/bad.txt"
r=0; for fam in ge5 eq5; do CG9_FAMILY=$fam "$S" "$T/bad.txt" < "$T/w1" > /dev/null 2>&1 && r=1; done
[ $r -eq 0 ] && ok "5. a nonzero pool weight is refused (ge5, eq5)" || no "5. a nonzero pool weight was accepted"
G=$( [ -n "$NAUTY" ] && echo "$NAUTY/geng" || command -v geng )
if [ -n "$G" ] && [ -x "$G" ]; then
  for x in ge5:33156 eq5:47449; do
    fam=${x%%:*}; nw=${x#*:}
    bash "$D/scripts/make_windows.sh" "$T/windows_$fam.g6" "$fam" > /dev/null 2>&1
    h=$(LC_ALL=C sort "$T/windows_$fam.g6" | sha256sum | cut -c1-64)
    e=$(awk -v f="windows_$fam.g6" '$2 == f {print $1}' "$D/expected/lists.sha256")
    [ "$(wc -l < "$T/windows_$fam.g6")" -eq "$nw" ] && [ "$h" = "$e" ] \
      && ok "6. make_windows.sh $fam: $nw classes, sha256 = expected/lists.sha256" || no "6. make_windows.sh $fam"
  done
else echo "skip: 6 (no geng; set NAUTY)"; fi
[ $fail -eq 0 ] && echo "PASS" || echo "FAILED"
exit $fail
