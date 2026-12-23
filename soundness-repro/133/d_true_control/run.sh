#!/usr/bin/env bash
set -e
git init -q . ; git config user.email a@b.c; git config user.name x
echo 'static int g(void) { return 1; } int f(void) { return 3; }' > p.c
echo 'verifying "p.c"; int32 g() { ensures result == 1; } int32 f() { ensures result == 3; }' > p.click
git add p.c p.click; git commit -qm base
"$CLICK" verify p.click || { echo BASELINE-FAILED; exit 91; }
echo 'static int g(void) { int a = 1; return a; } int f(void) { return 3; }' > p.c
"$CLICK" verify --changed-since HEAD p.click
