#!/bin/bash
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# make_windows.sh OUT -- the window list: every graph on 9 vertices with no regular induced subgraph on exactly six
# vertices, one per class under isomorphism and complementation (the score sums both orientations, so one graph per
# complementary pair suffices). Generated from scratch with nauty: geng 9 (all 274,668 graphs on 9 vertices) ->
# noreg6 -> labelg (canonical form of G) and complg | labelg (canonical form of its complement) -> the smaller of the
# two strings -> sort -u. Expected: 191,776 graphs before the complement reduction, 95,902 classes.
# Second argument FAMILY (default eq6): eq6 = no regular induced subgraph on exactly 6 vertices (noreg6, as above);
# ge6 = none on 6, 7, 8 or 9 vertices (regtypes filter 6 9): 188,560 graphs, 94,293 classes.
# ge5 = none on 5..9 vertices (regtypes filter 5 9): 66,308 graphs, 33,156 classes; eq5 = none on exactly 5 vertices
# (regtypes filter 5 5): 94,893 graphs, 47,449 classes (the graph counts agree with the table in arXiv:2604.08215).
# ge7 = none on 7..9 vertices (regtypes filter 7 9): 268,920 graphs, 134,476 classes.
# eq7 = none on exactly 7 vertices (regtypes filter 7 7): 269,646 graphs, 134,841 classes.
# ge656 = none on 6..9 vertices and no K5 (regtypes filter 6 9 5): 165,591 graphs, up to isomorphism only (as eq656).
# eq656 = no regular induced subgraph on exactly 6 vertices and no K5 (regtypes filter 6 6 5): 168,680 graphs up to
# isomorphism only (the family is not closed under complements and its score has one orientation: no complement step).
# Needs nauty's geng, labelg, complg in $NAUTY (default: on PATH) and bin/noreg6, bin/regtypes.
set -euo pipefail
OUT=${1:?output file}; FAM=${2:-eq6}; B=$(cd "$(dirname "$0")/.." && pwd)/bin; NAUTY=${NAUTY:-}
g() { if [ -n "$NAUTY" ]; then "$NAUTY/$1" "${@:2}"; else "$1" "${@:2}"; fi; }
wc() { command wc "$@" | tr -d ' '; }   # macOS pads the count with spaces
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
case "$FAM" in
  eq6) g geng -q 9 | "$B/noreg6" > "$T/w.g6" ;;
  ge6) g geng -q 9 | "$B/regtypes" filter 6 9 > "$T/w.g6" ;;
  ge5) g geng -q 9 | "$B/regtypes" filter 5 9 > "$T/w.g6" ;;
  eq5) g geng -q 9 | "$B/regtypes" filter 5 5 > "$T/w.g6" ;;
  ge7) g geng -q 9 | "$B/regtypes" filter 7 9 > "$T/w.g6" ;;
  eq7) g geng -q 9 | "$B/regtypes" filter 7 7 > "$T/w.g6" ;;
  eq656|ge656) hi=6; [ "$FAM" = eq656 ] || hi=9
         g geng -q 9 | "$B/regtypes" filter 6 $hi 5 | g labelg -q | LC_ALL=C sort -u > "$OUT"
         echo "window classes (isomorphism only): $(wc -l < "$OUT")"; exit 0 ;;
  *) echo "make_windows.sh: FAMILY must be eq6, ge6, ge5, eq5, ge7, eq7, eq656 or ge656" >&2; exit 1 ;;
esac
g labelg -q < "$T/w.g6" > "$T/c.g6"
g complg -q < "$T/w.g6" | g labelg -q > "$T/cc.g6"
echo "windows before the complement reduction: $(wc -l < "$T/c.g6")"
paste -d ' ' "$T/c.g6" "$T/cc.g6" | LC_ALL=C awk '{print ($1 < $2) ? $1 : $2}' | LC_ALL=C sort -u > "$OUT"
echo "window classes (isomorphism and complementation): $(wc -l < "$OUT")"
