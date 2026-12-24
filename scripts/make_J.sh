#!/bin/bash
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# make_J.sh OUT_PAIR OUT_TRIPLE -- the lists of possible common-neighbour graphs J for the local terms: J is the
# graph induced by the common neighbours of two (pair list) or three (triple list) pairwise non-adjacent vertices of a
# graph with no regular induced 6-vertex subgraph, so J has no induced C4 (with the two roots: 4-regular on six), no
# K5 (with one root: K6) and no regular induced 6-vertex subgraph; the triple list also has no independent 3-set (with
# the three roots: K_{3,3}). Built by one-vertex extension from the empty graph: jenum adds a vertex in every allowed
# way, labelg + sort -u removes isomorphic copies; every allowed graph arises from an allowed graph with one vertex
# fewer (delete any vertex), so every order is complete. Stops at the first empty order.
# Expected pair counts by order 0..16: 1 1 2 4 10 27 90 362 1753 9392 48008 175693 272961 64517 1486 26 0
# (574,333 graphs); triple list: 60 graphs. Needs nauty's labelg ($NAUTY or PATH) and bin/jenum.
set -euo pipefail
OP=${1:?pair output}; OT=${2:?triple output}; B=$(cd "$(dirname "$0")/.." && pwd)/bin; NAUTY=${NAUTY:-}
g() { if [ -n "$NAUTY" ]; then "$NAUTY/$1" "${@:2}"; else "$1" "${@:2}"; fi; }
wc() { command wc "$@" | tr -d ' '; }   # macOS pads the count with spaces
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
for kind in pair triple; do
  opt=""; [ $kind = triple ] && opt="--triple"
  echo "?" > "$T/${kind}_00.g6"; counts=1
  for m in $(seq 0 20); do
    a=$(printf '%02d' $m); b=$(printf '%02d' $((m + 1)))
    "$B/jenum" $opt < "$T/${kind}_$a.g6" 2> /dev/null | g labelg -q | LC_ALL=C sort -u > "$T/${kind}_$b.g6"
    counts="$counts $(wc -l < "$T/${kind}_$b.g6")"
    [ -s "$T/${kind}_$b.g6" ] || break
  done
  echo "J $kind counts by order 0..: $counts"
  out=$OP; [ $kind = triple ] && out=$OT
  cat "$T/${kind}"_??.g6 > "$out"
  echo "J $kind list: $(wc -l < "$out") graphs"
done
