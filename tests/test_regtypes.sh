#!/bin/bash
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# test_regtypes.sh -- regression test for bin/regtypes (2026-12-20). Fixture tests/data/w_types.g6: 174 eq6 windows
# (40 with a regular 8-set, 5 regular 9-sets, 41 with a C7-type 7-set, 42 with a K3+C4-type one, 50 with none),
# expected counts tests/data/w_types.expected from an independent Python implementation (classify.py, the
# brute-force subset enumeration the 35 results were first computed with). Checks: (1) classify = expected;
# (2) filter 6 6 keeps all 174 (every fixture graph is an eq6 window); (3) filter 6 9 keeps exactly those with
# r7 = r8 = r9 = 0; (4) the empty graph on 9 vertices: dropped by filter 6 6, refused by classify.
# Usage: bash tests/test_regtypes.sh (from anywhere); exit 0 = all pass.
set -u
D=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
make -C "$D" -s bin/regtypes || { echo "FAIL: build"; exit 1; }
R=$D/bin/regtypes; F=$D/tests/data/w_types.g6; E=$D/tests/data/w_types.expected; fail=0
ok() { echo "ok: $*"; }; no() { echo "FAIL: $*"; fail=1; }
"$R" classify < "$F" | cut -d' ' -f2- | tr ' ' '\t' > "$T/got"
cmp -s "$T/got" "$E" && ok "1. classify = the independent counts on $(wc -l < "$F") windows" || no "1. classify differs"
[ "$("$R" filter 6 6 < "$F" | wc -l)" -eq "$(wc -l < "$F")" ] && ok "2. filter 6 6 keeps every eq6 window" || no "2. filter 6 6"
paste -d' ' "$F" <(tr '\t' ' ' < "$E") | awk '$2 + $3 + $4 == 0 {print $1}' > "$T/want"
"$R" filter 6 9 < "$F" > "$T/ge"
cmp -s "$T/ge" "$T/want" && ok "3. filter 6 9 keeps the $(wc -l < "$T/want") windows with no regular 7-, 8- or 9-set" || no "3. filter 6 9"
[ "$(echo 'H??????' | "$R" filter 6 6 | wc -l)" -eq 0 ] && ok "4a. empty graph on 9 dropped by filter 6 6" || no "4a"
echo 'H??????' | "$R" classify > /dev/null 2>&1 && no "4b. classify accepted a graph with a regular 6-set" || ok "4b. classify refuses a graph with a regular 6-set"
# 5. filter 6 6 5 (family eq656, 2026-12-21): the three eq656 windows kept, K5 + 4 isolated vertices dropped (and kept
#    by filter 7 7, which does not look for cliques); on the fixture it is filter 6 6 minus the graphs with a K5 found by
#    an independent search (awk on the adjacency matrix)
W3=$D/tests/data/s9_w656.g6; K5=$D/tests/data/s9_k5.g6
[ "$("$R" filter 6 6 5 < "$W3" | wc -l)" -eq 3 ] && [ "$("$R" filter 6 6 5 < "$K5" | wc -l)" -eq 0 ] \
  && [ "$("$R" filter 7 7 < "$K5" | wc -l)" -eq 1 ] && ok "5a. filter 6 6 5 keeps the 3 eq656 windows, drops K5" || no "5a. filter 6 6 5"
python3 -I - "$F" > "$T/k5" <<'PY'
import sys, itertools
for l in open(sys.argv[1]):
    l = l.strip(); b = ''.join(format(ord(c) - 63, '06b') for c in l[1:]); k = 0; E = set()
    for j in range(1, 9):
        for i in range(j):
            if b[k] == '1': E.add((i, j))
            k += 1
    if not any(all(e in E for e in itertools.combinations(c, 2)) for c in itertools.combinations(range(9), 5)): print(l)
PY
"$R" filter 6 6 5 < "$F" > "$T/nok5"
cmp -s "$T/k5" "$T/nok5" && ok "5b. filter 6 6 5 on the fixture: $(wc -l < "$T/nok5") of $(wc -l < "$F"), as the Python search" || no "5b. K5 filter differs"
echo "$([ $fail -eq 0 ] && echo PASS || echo FAIL): test_regtypes.sh"
exit $fail
