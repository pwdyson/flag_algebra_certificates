#!/bin/bash
# SPDX-FileCopyrightText: 2026 Paul W. Dyson
# SPDX-License-Identifier: GPL-3.0-or-later
# test_check_all.sh -- check_all.sh's verdicts (with a stand-in check.sh) and check.sh's refusal of a certificate that
# does not match its claim file. Takes seconds; needs no certificate and no nauty. Exit 0 = all pass.
set -u
command -v sha256sum > /dev/null || sha256sum() { shasum -a 256; }
D=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; bad=0
is() { if [ "$2" = "$3" ]; then echo "PASS: $1"; else echo "FAIL: $1 (expected '$2', got '$3')"; bad=1; fi; }
mkdir -p "$T/a/certificates" "$T/a/expected"; cp "$D/check_all.sh" "$T/a/"
cat > "$T/a/check.sh" <<'S'
#!/bin/bash
b=$(basename "$1" .txt); echo "[2026-01-01 00:00:00] check.sh $1 (jobs $2)"; echo "[$(date '+%F %T')] line $b"
case $b in cert_bad) echo "[2026-01-01 00:00:01] CHECK FAILED"; exit 1 ;; cert_lies) echo "[2026-01-01 00:00:01] CHECK FAILED"; exit 0 ;; esac
echo "[2026-01-01 00:00:01] CERTIFICATE VERIFIED: $b"
S
for b in good bad lies differs gone; do
  printf 'family ge5\nstatement about %s\n' $b > "$T/a/certificates/cert_$b.claim"; echo x > "$T/a/certificates/cert_$b.txt"
  printf 'line cert_%s\nCERTIFICATE VERIFIED: cert_%s\n' $b $b > "$T/a/expected/check_cert_$b.txt"; done
rm "$T/a/certificates/cert_gone.txt"; echo extra >> "$T/a/expected/check_cert_differs.txt"
o=$(bash "$T/a/check_all.sh" 2); rc=$?
is "exit code with failures" 1 $rc
v() { echo "$o" | awk -v b="cert_$1" '$2 == b {print $1}'; }
is "verified, output as expected" PASS "$(v good)"; is "check.sh fails" FAIL "$(v bad)"
is "no VERIFIED line although exit 0" FAIL "$(v lies)"; is "output not as expected" DIFFERS "$(v differs)"
is "certificate absent" MISSING "$(v gone)"; is "count" "1 of 5 PASS" "$(echo "$o" | tail -n 1)"
bash "$T/a/check_all.sh" 2 "$T/a/certificates/cert_good.txt" > /dev/null; is "exit code, one good certificate named" 0 $?
bash "$T/a/check_all.sh" many > /dev/null 2>&1; is "bad JOBS refused" 2 $?
# check.sh itself: the hash in the claim file
mkdir "$T/b"; cp -r "$D/check.sh" "$D/Makefile" "$D/src" "$D/scripts" "$D/expected" "$T/b/"
h() { printf 'family ge5\nwindows all\ndeg none\n%sstatement none\n' "$1" > "$T/b/c.claim"; bash "$T/b/check.sh" "$T/b/c.txt" 1 2>&1; }
echo '17 9 1' > "$T/b/c.txt"; z=$(printf '0%.0s' $(seq 64))
is "wrong SHA-256 refused" 1 "$(h "sha256 $z"$'\n' | grep -c 'STOP: certificate SHA-256 differs')"
is "wrong MD5 refused" 1 "$(h "md5 ${z:0:32}"$'\n' | grep -c 'STOP: certificate MD5 differs')"
is "no hash refused" 1 "$(h '' | grep -c 'STOP: the claim file has neither')"
export NAUTY=$T/none; z=$(sha256sum < "$T/b/c.txt" | cut -c1-64)
is "no nauty: refused at the start" 1 "$(h "sha256 $z"$'\n' | grep -c "STOP: nauty's geng not found")"
[ $bad -eq 0 ] && echo "ALL PASS" || echo "SOME FAILED"; exit $bad
