#!/usr/bin/env bash
set -e
git init -q . ; git config user.email a@b.c; git config user.name x
cat > p.c <<'K'
static int32 zero(int32 x) { return 0; }
int32 caller(int32 x) { return zero(x); }
K
cat > project.click <<'K'
verifying "p.c";
int32 zero(int32 x) { ensures result == 0; }
int32 caller(int32 x) { ensures result == 0; }
K
git add p.c project.click; git commit -qm base
"$CLICK" verify project.click || { echo BASELINE-FAILED; exit 91; }
sed -i 's/return 0;/if (x > 0) { return 1; } return 0;/' p.c
sed -i 's/zero(int32 x) { ensures result == 0; }/zero(int32 x) { ensures result >= 0; }/' project.click
echo "== full verify (expected refusal)"; cp project.click full.click; if "$CLICK" verify full.click; then echo FULL-VERIFY-ACCEPTED; exit 92; fi; rm full.click
echo "== changed-since"; "$CLICK" verify --changed-since HEAD project.click
