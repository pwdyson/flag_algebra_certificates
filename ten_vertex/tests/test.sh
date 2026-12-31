#!/bin/bash
# SPDX-FileCopyrightText: 2026-2027 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# test.sh WINDOWS TOTALS LINKS8 -- score10 against brute force: the identity behind the squares on 6 roots on random hosts, and the part of these squares in 24 totals with random factors (about 2 minutes). Needs NAUTY.
# WINDOWS, TOTALS: from check.sh with KEEP_WORK=1; LINKS8: any links8 file.
set -eu; D=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -r "$T"' EXIT; H=$(head -n 1 "$3" | cut -d' ' -f1)
${CC:-cc} -O3 -w -I"$NAUTY" -o "$T/score10" "$D/../score10.c" "$NAUTY/gtools.o" "$NAUTY/nauty.a"; python3 -I "$D/lit6.py" host; python3 -I "$D/lit6.py" mk "$D/types6.txt" "$H" 3 7 900000 "$T/r6"
"$T/score10" "$1" "$2" "$3" - 777 9000 --list > "$T/l0" || true; "$T/score10" "$1" "$2" "$3" "$T/r6" 777 9000 --list > "$T/l1" || true
p=""; for k in 0 1 2; do for x in 0 1; do awk -v k=$k 'NR % 151 == 7 + k * 50 && n++ < 8' "$T/l$x" > "$T/m$x$k"; done; python3 -I "$D/lit6.py" cmp "$1" "$T/r6" "$T/m0$k" "$T/m1$k" & p="$p $!"; done; for q in $p; do wait "$q"; done; echo "test.sh: PASS"
