#!/bin/bash
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# test_mac_tools.sh -- check.sh with the command-line tools of macOS 12, imitated on Linux: no sha256sum and no md5sum
# (shasum and md5 instead), split without -d, readlink without -f, wc with padded counts. Runs check_all.sh on
# certificates/cert_ge5_n17.txt with these tools; it must report PASS (verified, output exactly as in expected/).
# About 5 minutes. Needs nauty ($NAUTY or PATH) and shasum; skipped when the certificate is absent. Exit 0 = pass.
set -u
D=$(cd "$(dirname "$0")/.." && pwd); c=$D/certificates/cert_ge5_n17.txt
[ -f "$c" ] || { echo "skip: $c is not there"; exit 0; }
command -v shasum > /dev/null || { echo "skip: no shasum"; exit 0; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; mkdir "$T/bin"
IFS=: read -r -a dirs <<< "$PATH"
for d in "${dirs[@]}"; do
  for f in "$d"/*; do
    b=${f##*/}
    case $b in sha*sum|md5sum|split|readlink|wc) [ "$b" = shasum ] || continue ;; esac
    [ -x "$f" ] && [ ! -e "$T/bin/$b" ] && ln -s "$f" "$T/bin/$b"
  done
done
WC=$(command -v wc); SP=$(command -v split); MD=$(command -v md5sum || true)
printf '#!/bin/bash\n"%s" "$@" | awk '"'"'{printf "%%8d", $1; $1 = ""; print}'"'"'\n' "$WC" > "$T/bin/wc"
printf '#!/bin/bash\nfor a in "$@"; do case $a in -d) echo "split: illegal option -- d" >&2; exit 64 ;; esac; done\nexec "%s" "$@"\n' "$SP" > "$T/bin/split"
printf '#!/bin/bash\necho "readlink: illegal option -- f" >&2; exit 1\n' > "$T/bin/readlink"
if [ -n "$MD" ]; then rm -f "$T/bin/md5"; printf '#!/bin/bash\n"%s" | cut -c1-32\n' "$MD" > "$T/bin/md5"; fi
chmod +x "$T/bin/wc" "$T/bin/split" "$T/bin/readlink" "$T/bin/md5"
export PATH=$T/bin; hash -r
if command -v sha256sum > /dev/null; then echo "FAIL: sha256sum is still found"; exit 1; fi
[ "$(printf 'a\nb\n' | wc -l)" = "       2" ] || { echo "FAIL: the stand-in wc does not pad"; exit 1; }
bash "$D/check_all.sh" 4 "$c" && echo "PASS: test_mac_tools.sh" || { echo "FAIL: test_mac_tools.sh"; exit 1; }
