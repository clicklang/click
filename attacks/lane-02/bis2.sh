#!/bin/bash
S=${LANE02:?}; cd $S/all; export CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=4
for m in "$@"; do git checkout -q --detach $m || exit 1; t=$(git log -1 --format=%h)
 [ -f $S/bin/q-$t ] || { cargo build --release --bin click > $S/ng/q-$t.log 2>&1 && cp target/release/click $S/bin/q-$t; }
 echo "== $t $(date -u +%T) $(git log -1 --format=%s | cut -c1-60)"; (cd $S/combo; ./run.py cases/s.txt q-$t | grep -A1 '^[A-Z]' | paste - - | sed 's/refused true//' | cut -c1-90); done; echo BDONE
