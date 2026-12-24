#!/bin/bash
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# check_caps.sh CERT WORKDIR [FAMILY] -- checks the value B of every "cap k mask B ..." line of a certificate from
# scratch. FAMILY: ge7 (default; no regular induced subgraph on 7 or more vertices; program bin/poolext) or ge656 (none on
# 6 or more vertices, and no K5; program bin/geext). For family eq7 see scripts/caps_ramsey.py.
# A cap line states: in every graph of the family, at most B vertices are
# adjacent to none of an induced copy of S (the graph on k vertices with adjacency mask `mask`). Those vertices span a
# graph A with S + A (disjoint union) again in the family. The program lists, one vertex at a time and up to isomorphism
# (nauty's labelg), every such A (its header gives why one-vertex extension reaches them all), until none is left; the
# largest order reached must be <= B. A sample of the last order is then checked against the definition directly (every
# subset of S + A, --raw). Needs labelg in $NAUTY (default: on PATH). Prints one RESULT line per cap; exit 0 = all hold.
set -u -o pipefail
C=${1:?certificate}; W=${2:?work directory}; FAM=${3:-ge7}; B=$(cd "$(dirname "$0")/.." && pwd)/bin; NAUTY=${NAUTY:-}
case "$FAM" in ge7) X=poolext ;; ge656) X=geext ;; *) echo "check_caps.sh: FAMILY must be ge7 or ge656"; exit 1 ;; esac
g() { if [ -n "$NAUTY" ]; then "$NAUTY/$1" "${@:2}"; else "$1" "${@:2}"; fi; }
wc() { command wc "$@" | tr -d ' '; }   # macOS pads the count with spaces
export LC_ALL=C; mkdir -p "$W/tmp"; fail=0; nl=0
while read -r k mask cap; do
  nl=$((nl + 1)); nm=cap_${k}_$mask; echo "?" > "$W/$nm.0"; m=0; counts=""
  while :; do
    "$B/$X" "$k" "$mask" < "$W/$nm.$m" 2> /dev/null | g labelg -q | sort -u -S 1G -T "$W/tmp" > "$W/$nm.$((m + 1))" \
      || { echo "RESULT cap k $k mask $mask: $X / labelg failed at order $((m + 1))"; fail=1; continue 2; }
    [ -s "$W/$nm.$((m + 1))" ] || break
    rm -f "$W/$nm.$m"; m=$((m + 1)); counts="$counts $m:$(wc -l < "$W/$nm.$m")"
    [ $m -le 20 ] || { echo "RESULT cap k $k mask $mask: beyond order 20"; fail=1; continue 2; }
  done
  r=$(awk -v n="$(wc -l < "$W/$nm.$m")" 'BEGIN {s = int(n / 30) + 1} NR % s == 0' "$W/$nm.$m" | "$B/$X" "$k" "$mask" --raw)
  rc=$?; v=PASS; { [ "$m" -le "$cap" ] && [ $rc -eq 0 ]; } || { v=FAIL; fail=1; }
  echo "RESULT cap k $k mask $mask: largest A $m, cap $cap: $v; counts$counts; definition check on a sample of order $m: $r"
  rm -f "$W/$nm".*
done < <(awk '$1 == "cap" {print $2, $3, $4}' "$C" | sort -u)
[ $nl -gt 0 ] || { echo "no cap lines"; exit 1; }
[ $fail -eq 0 ] && echo "CAPS OK: $nl cap values hold" || echo "CAPS FAIL"
exit $fail
