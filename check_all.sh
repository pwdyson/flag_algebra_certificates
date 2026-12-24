#!/bin/bash
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# check_all.sh [JOBS] [CERT ...] -- runs check.sh on every certificate that has a claim file in certificates/ (or on the
# certificates named), one after the other, and prints one line each:
#   PASS     verified, and the output is the one in expected/ (times and the first line, which has the path, left out)
#   DIFFERS  verified, but the output is not the expected one (or there is no expected output)
#   FAIL     not verified        MISSING  the certificate is not there (see README.md, Quick start)
# JOBS: processes for check.sh (default 4). Exit 0 only if every line is PASS. Full outputs: the check_*.log files.
set -u
D=$(cd "$(dirname "$0")" && pwd); J=${1:-4}; [ $# -gt 0 ] && shift
case $J in ''|*[!0-9]*|0) echo "usage: check_all.sh [JOBS] [CERT ...]" >&2; exit 2 ;; esac
[ $# -gt 0 ] || { set -- "$D"/certificates/*.claim; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; np=0; n=0
plain() { sed -e 1d -e 's/^\[[^]]*\] //' "$1"; }
for c in "$@"; do
  c=${c%.claim}; c=${c%.txt}; b=$(basename "$c"); n=$((n + 1)); t0=$(date +%s)
  if [ ! -f "$c.txt" ]; then r=MISSING
  elif ! bash "$D/check.sh" "$c.txt" "$J" > "$T/out" 2>&1 || ! tail -n 1 "$T/out" | grep -q 'CERTIFICATE VERIFIED'; then r=FAIL
  elif plain "$T/out" | cmp -s - "$D/expected/check_$b.txt"; then r=PASS; np=$((np + 1))
  else r=DIFFERS; fi
  st=$(awk '$1 == "statement" {sub(/^[^ ]+ /, ""); print; exit}' "$c.claim" 2> /dev/null)
  printf '%-8s %-24s %5d s  %s\n' "$r" "$b" $(($(date +%s) - t0)) "$st"
done
echo "$np of $n PASS"; [ "$np" -eq "$n" ]
