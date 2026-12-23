#!/bin/bash
# build each PR in order; copy binary
S=/tmp/claude-0/s/559362094638/scratchpad; cd /home/user/rv
for n in "$@"; do git checkout -q -f --detach refs/review/$n || { echo "co fail $n" >>$S/build.log; continue; }
 if CARGO_BUILD_JOBS=3 cargo build --bin click >$S/build-$n.log 2>&1; then cp target/debug/click $S/bin/click-$n && strip $S/bin/click-$n; echo "$(date -u +%T) ok $n $(git rev-parse --short HEAD)" >>$S/build.log; else echo "$(date -u +%T) FAIL $n" >>$S/build.log; fi; done
echo "$(date -u +%T) done" >>$S/build.log
