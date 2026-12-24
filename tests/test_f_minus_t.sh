#!/bin/bash
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# test_f_minus_t.sh -- rebuilds the table of F_MINUS_T.md from the bounds on R(k,k) and N_{>=k} below and compares every
# order n = 1..300: the ranges, t(n), f(n) and the difference. Also: the N_{>=5} and N_{>=7} bounds are those of the
# claim files in certificates/, and a table with one changed entry is refused. It checks the arithmetic of the table; the
# bounds themselves are from the references named there. Needs python3 only.
set -u
D=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cat > "$T/t.py" <<'EOF'
import glob, os, re, sys
table, certs = sys.argv[1], sys.argv[2]
# lowest and highest possible value of R(k,k) (k = 1..8) and of N_{>=k} (k = 1..8); None = no bound used
R = {1: (1, 1), 2: (2, 2), 3: (6, 6), 4: (18, 18), 5: (43, 46), 6: (102, 160), 7: (205, 492), 8: (282, None)}
N = {1: (1, 1), 2: (2, 2), 3: (5, 5), 4: (7, 7), 5: (17, 17), 6: (21, 29), 7: (30, 93), 8: (None, None)}
bad = []
for k in (5, 7):
    hosts = [int(re.search(r'_n(\d+)\.claim$', f).group(1)) for f in glob.glob(os.path.join(certs, f'cert_ge{k}_n*.claim'))]
    if hosts != [N[k][1]]:
        bad.append(f'N_(>={k}) <= {N[k][1]} in this test, certificates for {hosts}')
def span(B, n):
    """least and greatest k (greatest None = not bounded by B) with B_k <= n possible"""
    lo = max(k for k, (a, b) in B.items() if b is not None and b <= n)
    not_yet = [k for k, (a, b) in B.items() if a is not None and a > n]     # B_k > n for certain
    return lo, (min(not_yet) - 1 if not_yet else None)
def want(n):
    tl, th = span(R, n); fl, fh = span(N, n); fl = max(fl, tl)
    if th is None:
        th = 8                                    # R(9,9) >= 565 > 300: t(n) <= 8 in this table
    return tl, th, fl, fh, max(0, fl - th), (None if fh is None else fh - tl)
def nums(s):
    return [int(x) for x in re.findall(r'\d+', s)]
seen = {}
for line in open(table, encoding='utf-8'):
    c = [x.strip() for x in line.split('|')[1:-1]]
    if len(c) != 5 or not re.fullmatch(r'\d+(-\d+)?', c[0]):
        continue
    r = nums(c[0])
    for n in range(r[0], r[-1] + 1):
        if n in seen:
            bad.append(f'n = {n} twice')
        seen[n] = c
if sorted(seen) != list(range(1, 301)):
    bad.append('the rows do not cover 1..300 once each')
prev = None; rows = 0
for n in sorted(seen):
    c = seen[n]; tl, th, fl, fh, dl, dh = want(n)
    t = nums(c[1]); f = nums(c[2]); d = nums(c[3])
    if t != list(range(tl, th + 1)):
        bad.append(f'n = {n}: t(n) "{c[1]}", rebuilt {tl}..{th}')
    f_ok = f == list(range(fl, fh + 1)) if fh is not None else (c[2].startswith('>=') and f[0] == fl)
    if not f_ok:
        bad.append(f'n = {n}: f(n) "{c[2]}", rebuilt {fl}..{fh}')
    d_ok = d == list(range(dl, dh + 1)) if dh is not None else (c[3].startswith('>=') and d == [dl])
    if not d_ok:
        bad.append(f'n = {n}: difference "{c[3]}", rebuilt {dl}..{dh}')
    if want(n) != prev:
        rows += 1
    prev = want(n)
print(f'{len(seen)} orders, {rows} different rows rebuilt, {len(set(id(c) for c in seen.values()))} rows in the file, {len(bad)} differences')
for b in bad[:10]:
    print(' ', b)
sys.exit(1 if bad else 0)
EOF
NF=0
ok() { if [ "$2" = "$3" ]; then echo "PASS: $1"; else echo "FAIL: $1 (exit $3, want $2)"; NF=$((NF + 1)); fi; }
python3 -I "$T/t.py" "$D/F_MINUS_T.md" "$D/certificates"; ok "the table is the one the bounds give" 0 $?
i=0
for e in 's/^| 46-92 | 5 /| 46-92 | 6 /' 's/^| 46-92 /| 46-93 /' 's/^| 30-42 | 4 | >= 6 | >= 2 /| 30-42 | 4 | >= 6 | >= 1 /'; do
  i=$((i + 1)); sed -e "$e" "$D/F_MINUS_T.md" > "$T/m$i.md"
  cmp -s "$T/m$i.md" "$D/F_MINUS_T.md" && { echo "FAIL: change $i does not apply"; NF=$((NF + 1)); }
  python3 -I "$T/t.py" "$T/m$i.md" "$D/certificates" > /dev/null; ok "changed table $i is refused" 1 $?
done
[ $NF = 0 ] && echo "ALL PASS" || { echo "$NF FAILED"; exit 1; }
