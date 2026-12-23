#!/usr/bin/env bash
set -e
git init -q . ; git config user.email a@b.c; git config user.name x
echo 'static int g(void) { return 1; } int f(void) { return 3; }' > p.c
echo 'verifying "p.c"; int32 g() { ensures result == 1; } int32 f() { ensures result == 3; }' > p.click
git add p.c p.click; git commit -qm base
"$CLICK" verify p.click || { echo BASELINE-FAILED; exit 91; }
echo 'static int g(void) { return 2; } int f(void) { return 3; }' > p.c
echo "== full verify (expected refusal)"; cp p.click full.click; if "$CLICK" verify full.click; then echo FULL-VERIFY-ACCEPTED; exit 92; fi; rm full.click
echo "== changed-since"; "$CLICK" verify --changed-since HEAD p.click
