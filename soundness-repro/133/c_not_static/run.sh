#!/usr/bin/env bash
set -e
git init -q . ; git config user.email a@b.c; git config user.name x
echo 'int g(void) { return 1; } int f(void) { return g(); }' > p.c
echo 'verifying "p.c"; int32 g() { ensures result == 1; } int32 f() { ensures result == 1; }' > p.click
git add p.c p.click; git commit -qm base
"$CLICK" verify p.click || { echo BASELINE-FAILED; exit 91; }
echo 'int g(void) { return 2; } int f(void) { return g(); }' > p.c
echo "== changed-since"; "$CLICK" verify --changed-since HEAD p.click || exit 1
