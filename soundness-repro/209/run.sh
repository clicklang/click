#!/usr/bin/env bash
# usage: CLICK=<binary> ./run.sh ; exit 0 means the stale theorem is accepted
set -e; w=$(mktemp -d); cd "$w"; git init -q .; git config user.email a@b; git config user.name a
echo 'struct S { int x; };  int f(void) { return 1; }' > s.c
printf 'verifying "s.c";\ntheorem t(s: struct S*) { ensures address(s + 1) == address(s) + 4u64 by { close(); } }\nint32 f() { ensures result == 1; }\n' > s.click
echo .click > .gitignore; git add .; git commit -qm A; "$CLICK" verify s.click
sed -i 's/int x; }/int x; int y; }/' s.c; git commit -qam B
"$CLICK" verify s.click > full.txt 2>&1 && { echo "full verify accepts too"; exit 1; }
"$CLICK" verify --changed-since HEAD~1 s.click
