#!/bin/bash
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# test_caps.sh -- regression test of score9's cap lines, bound.py's cap bound and check_caps.sh / poolext (2026-12-22).
# Fixtures (tests/data): s9_w_ge7.g6 = 40 ge7 windows; s9_caps.txt = a certificate with no squares, zero pools and the
# seven ge7 caps (scripts/check_caps.sh) with random weights on every type met in those windows; s9_caps_rel.txt = the
# same with each type given by another member of its class (the vertices outside S relabelled); s9_caps.expected =
# score9's totals at the commit that added caps, which equal those of an independent program writing each window's
# cap terms as rows (type, |P n R|, x in P), checked when the fixture was made.
# Checks: (1) totals = stored; (2) regrouped = literal definition (all 9! orderings) on 4 windows; (3) the relabelled
# types give the same totals; (4) planted errors: a weight changed, a B changed -> totals differ; a type listed twice,
# a negative weight -> refused; (8) one orientation: the caps of the window as given only, family ge656 (fixtures
# s9_caps656.txt = 4 cap lines cut from cert_ge656_n29, s9_w_ge656.g6 = 3 windows); (9) caps_ramsey.py; (10) as (7) for
# family ge656; (5) on a random 11-vertex ge7 host, the sum of
# the totals over all its 9-subsets equals the direct sum over (R, S) of w (n - 8)(B - |P|) (tests/cap_host_test.py);
# (6) bound.py accepts the fixture and refuses a negative cap weight; (7) with nauty: check_caps.sh passes the caps
# C6, 2K3, 3K2 at their values 5, 6, 3 (largest A found 5, 6, 3) and fails each lowered by 1.
# Usage: NAUTY=/path/to/nauty bash tests/test_caps.sh (7 is skipped without labelg); ~1 min; exit 0 = pass.
set -u
D=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
NAUTY=${NAUTY:-}
make -C "$D" -s bin/score9 bin/poolext bin/geext || { echo "FAIL: build"; exit 1; }
S=$D/bin/score9; F=$D/tests/data; fail=0
ok() { echo "ok: $*"; }; no() { echo "FAIL: $*"; fail=1; }
s9() { CG9_FAMILY=ge7 "$S" "$1" < "$F/s9_w_ge7.g6" 2> /dev/null; }
s9 "$F/s9_caps.txt" > "$T/a"
cmp -s "$T/a" "$F/s9_caps.expected" && [ "$(wc -l < "$T/a")" -eq 40 ] && ok "1. totals on 40 ge7 windows = stored" \
  || no "1. totals differ from stored"
head -n 4 "$F/s9_w_ge7.g6" | CG9_FAMILY=ge7 "$S" --literal "$F/s9_caps.txt" 2> /dev/null > "$T/lit"
head -n 4 "$T/a" | cmp -s - "$T/lit" && [ -s "$T/lit" ] && ok "2. regrouped = literal on 4 windows" || no "2. regrouped / literal"
s9 "$F/s9_caps_rel.txt" | cmp -s - "$T/a" && ok "3. relabelled types: same totals" || no "3. relabelled types"
awk '$1 == "cap" && !d {$7 = $7 + 1; d = 1} {print}' "$F/s9_caps.txt" > "$T/w.txt"
awk '$1 == "cap" && !d {$4 = $4 + 1; d = 1} {print}' "$F/s9_caps.txt" > "$T/B.txt"
awk '$1 == "cap" && !d {$5 = $5 + 1; $0 = $0 " " $6 " " $7; d = 1} {print}' "$F/s9_caps.txt" > "$T/dup.txt"
awk '$1 == "cap" && !d {$7 = -1; d = 1} {print}' "$F/s9_caps.txt" > "$T/neg.txt"
s9 "$T/w.txt" | cmp -s - "$T/a" && no "4a. changed weight not seen" || ok "4a. changed weight seen"
s9 "$T/B.txt" | cmp -s - "$T/a" && no "4b. changed B not seen" || ok "4b. changed B seen"
s9 "$T/dup.txt" > /dev/null && no "4c. duplicate type accepted" || ok "4c. duplicate type refused"
s9 "$T/neg.txt" > /dev/null && no "4d. negative weight accepted" || ok "4d. negative weight refused"
# one orientation (family ge656): the cap terms count once, in the window's own orientation
"$S" "$F/s9_caps.txt" < "$F/w_types.g6" 2> /dev/null > "$T/two"
CG9_ONEORIENT=1 "$S" "$F/s9_caps.txt" < "$F/w_types.g6" 2> /dev/null > "$T/one"
[ "$(wc -l < "$T/one")" -eq "$(wc -l < "$F/w_types.g6")" ] && awk '$3 != 0 {n++} END {exit !n}' "$T/one" \
  && awk '{print $1, $3}' "$T/two" > "$T/two0" && awk '{print $1, $2}' "$T/one" | cmp -s - "$T/two0" \
  && ok "8a. caps in one orientation = the orientation-0 column (nonzero on some window)" || no "8a. caps in one orientation"
CG9_FAMILY=ge656 "$S" "$F/s9_caps656.txt" < "$F/s9_w_ge656.g6" 2> /dev/null > "$T/g"
CG9_FAMILY=ge656 "$S" --literal "$F/s9_caps656.txt" < "$F/s9_w_ge656.g6" 2> /dev/null > "$T/gl"
[ "$(wc -l < "$T/g")" -eq 3 ] && cmp -s "$T/g" "$T/gl" && awk '$2 != 0 {n++} END {exit !n}' "$T/g" \
  && ok "8b. ge656: regrouped = literal on 3 windows" || no "8b. ge656 regrouped / literal"
CG9_FAMILY=ge656 "$S" "$F/s9_caps656.txt" < "$F/s9_k5.g6" > /dev/null 2>&1 && no "8c. ge656 accepted a K5" || ok "8c. ge656 refuses a window with a K5"
# eq7 cap values from Ramsey numbers
printf 'cap 4 45 13 0\ncap 4 0 22 0\ncap 6 0 0 0\n' > "$T/r.txt"; printf 'cap 4 45 12 0\n' > "$T/r1.txt"; printf 'cap 4 0 21 0\n' > "$T/r2.txt"
python3 -I "$D/scripts/caps_ramsey.py" "$T/r.txt" | grep -q '^CAPS OK: 3 cap values hold' \
  && ! python3 -I "$D/scripts/caps_ramsey.py" "$T/r1.txt" > /dev/null && ! python3 -I "$D/scripts/caps_ramsey.py" "$T/r2.txt" > /dev/null \
  && ok "9. caps_ramsey.py: C4 13, 4K1 22, 6K1 0 hold; 12 and 21 refused" || no "9. caps_ramsey.py"
r=$(python3 -I "$D/tests/cap_host_test.py" "$T" "$S") && ok "5. $r" || no "5. host sums: $r"
python3 -I "$D/scripts/bound.py" "$F/s9_caps.txt" | grep -q 'OVERFLOW BOUND OK' \
  && ! python3 -I "$D/scripts/bound.py" "$T/neg.txt" > /dev/null 2>&1 && ok "6. bound.py: fixture OK, negative weight refused" \
  || no "6. bound.py"
if [ -n "$NAUTY" ] && [ -x "$NAUTY/labelg" ] || command -v labelg > /dev/null; then
  printf '1 9 0\ncap 6 17957 5 0\ncap 6 25095 6 0\ncap 6 16417 3 0\n' > "$T/c.txt"
  out=$(NAUTY=$NAUTY bash "$D/scripts/check_caps.sh" "$T/c.txt" "$T/w7")
  echo "$out" | grep -q '^CAPS OK: 3 cap values hold' && [ "$(echo "$out" | grep -cE 'largest A (5, cap 5|6, cap 6|3, cap 3): PASS')" -eq 3 ] \
    && ok "7a. check_caps.sh: C6 5, 2K3 6, 3K2 3 hold" || no "7a. check_caps.sh: $out"
  for l in 'cap 6 17957 4 0' 'cap 6 25095 5 0' 'cap 6 16417 2 0'; do
    printf '1 9 0\n%s\n' "$l" > "$T/c1.txt"
    NAUTY=$NAUTY bash "$D/scripts/check_caps.sh" "$T/c1.txt" "$T/w8" > "$T/o1" && no "7b. '$l' passed" || ok "7b. '$l' fails"
  done
  # ge656: K3 6, 3K1 10, 5K1 0 (bin/geext); each lowered by 1 fails (a cap 0 cannot be lowered)
  printf '1 9 0\ncap 3 7 6 0\ncap 3 0 10 0\ncap 5 0 0 0\n' > "$T/c6.txt"
  out=$(NAUTY=$NAUTY bash "$D/scripts/check_caps.sh" "$T/c6.txt" "$T/w9" ge656)
  echo "$out" | grep -q '^CAPS OK: 3 cap values hold' && ok "10a. check_caps.sh ge656: K3 6, 3K1 10, 5K1 0 hold" || no "10a. check_caps.sh ge656: $out"
  for l in 'cap 3 7 5 0' 'cap 3 0 9 0'; do
    printf '1 9 0\n%s\n' "$l" > "$T/c1.txt"
    NAUTY=$NAUTY bash "$D/scripts/check_caps.sh" "$T/c1.txt" "$T/w10" ge656 > "$T/o1" && no "10b. ge656 '$l' passed" || ok "10b. ge656 '$l' fails"
  done
else echo "skip: 7, 10 (no labelg)"; fi
[ $fail -eq 0 ] && echo "PASS" || echo "FAIL"; exit $fail
