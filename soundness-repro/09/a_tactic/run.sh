#!/usr/bin/env bash
set -e
git init -q . ; git config user.email a@b.c; git config user.name x
echo 'void user() {}' > p.c
cat > project.click <<'K'
verifying "p.c";
tactic t(x: int32) { ensures x == x; } by { have x == x by close(); }
void user() { ensures 1 == 1; } by { t(0); }
K
git add p.c project.click; git commit -qm base
"$CLICK" verify project.click || { echo BASELINE-FAILED; exit 91; }
cat > project.click <<'K'
verifying "p.c";
tactic t(x: int32) { ensures 0 == 1; } by { have 0 == 1 by close(); }
void user() { ensures 1 == 1; } by { t(0); }
K
echo "== full verify (expected refusal)"; cp project.click full.click; if "$CLICK" verify full.click; then echo FULL-VERIFY-ACCEPTED; exit 92; fi; rm full.click
echo "== changed-since"; "$CLICK" verify --changed-since HEAD project.click
