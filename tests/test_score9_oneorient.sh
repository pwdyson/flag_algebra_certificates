#!/bin/bash
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# test_score9_oneorient.sh -- regression test for score9's one-orientation mode and family eq656 (2026-12-20).
# Fixtures (tests/data): s9_mix.txt = a 56-term certificate cut from cert_eq6_n35_deg15_19 (5 pair, all rooted3 /
# shape4 / tails lines, its pools and deg line); s9_mixc.txt = the same + a random "poolc 2 135" line;
# s9_mix_eq6.expected = score9 (before the one-orientation code, commit 417d335) on tests/data/w_types.g6;
# s9_w656.g6 = 3 eq656 windows (no regular six, no K5); s9_k5.g6 = K5 + 4 isolated vertices.
# Checks: (1) eq6 mode output unchanged; (2) CG9_ONEORIENT=1 on W gives the old orientation-0 column, on the
# complement of W the old orientation-1 column; (3) eq656 with pool 2c: the regrouped sums equal the literal
# definition (all 9! orderings; pool 2c from its definition, no complemented adjacency), and the stored values;
# (4) eq656 refuses a window with a K5; (5) a poolc line outside one-orientation mode is refused.
# Usage: NAUTY=/path/to/nauty bash tests/test_score9_oneorient.sh (complg needed for 2); ~30 s; exit 0 = pass.
set -u
D=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
NAUTY=${NAUTY:-}; CG=$( [ -n "$NAUTY" ] && echo "$NAUTY/complg" || command -v complg )
make -C "$D" -s bin/score9 || { echo "FAIL: build"; exit 1; }
S=$D/bin/score9; F=$D/tests/data; fail=0
ok() { echo "ok: $*"; }; no() { echo "FAIL: $*"; fail=1; }
"$S" "$F/s9_mix.txt" < "$D/tests/data/w_types.g6" > "$T/a" 2>/dev/null
cmp -s "$T/a" "$F/s9_mix_eq6.expected" && ok "1. eq6 mode unchanged (174 windows, squares + pools + deg)" || no "1. eq6 mode output changed"
CG9_ONEORIENT=1 "$S" "$F/s9_mix.txt" < "$D/tests/data/w_types.g6" 2>/dev/null | awk '{print $3}' > "$T/b0"
"$CG" -q < "$D/tests/data/w_types.g6" | CG9_ONEORIENT=1 "$S" "$F/s9_mix.txt" 2>/dev/null | awk '{print $3}' > "$T/b1"
awk '{print $3}' "$F/s9_mix_eq6.expected" | cmp -s - "$T/b0" && awk '{print $4}' "$F/s9_mix_eq6.expected" | cmp -s - "$T/b1" \
  && ok "2. one orientation = the old per-orientation columns (W and its complement)" || no "2. one orientation differs"
CG9_FAMILY=eq656 "$S" "$F/s9_mixc.txt" < "$F/s9_w656.g6" > "$T/c" 2>/dev/null
CG9_FAMILY=eq656 "$S" --literal "$F/s9_mixc.txt" < "$F/s9_w656.g6" > "$T/cl" 2>/dev/null
cmp -s "$T/c" "$T/cl" && cmp -s "$T/c" "$F/s9_w656.expected" && awk '$4 != 0 {n++} END {exit n == 0}' "$T/c" \
  && ok "3. eq656 + pool 2c: regrouped = literal = stored, pool 2c nonzero" || no "3. eq656 literal / regrouped / stored differ"
CG9_FAMILY=eq656 "$S" "$F/s9_mixc.txt" < "$F/s9_k5.g6" > /dev/null 2>&1 && no "4. K5 window accepted" || ok "4. eq656 refuses a K5 window"
"$S" "$F/s9_mixc.txt" < "$F/s9_w656.g6" > /dev/null 2>&1 && no "5. poolc accepted in two-orientation mode" || ok "5. poolc refused outside one-orientation mode"
echo "$([ $fail -eq 0 ] && echo PASS || echo FAIL): test_score9_oneorient.sh"
exit $fail
