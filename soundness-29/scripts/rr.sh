#!/bin/bash
# rr.sh dir : verify every case under base and PR binary $1
one(){ cd $1; out="$1"; for b in base $PR; do rm -rf .click; r=$(timeout 60 $S/bin/click-$b verify t.click 2>&1); rc=$?; out="$out $b=$rc"; done; [ $rc != 0 ] && out="$out ($(echo "$r" | grep -v '^$\|refreshing\|error:$\|could not\|search:$' | head -2 | tr '\n' ' '| cut -c1-230))"; echo "$out"; }
export -f one; export S=/tmp/claude-0/s/559362094638/scratchpad PR=$1 CLICK_CHARON=/home/user/click/target/charon/debug/charon; ls -d [TF]_*/ | tr -d / | xargs -P3 -I{} bash -c 'one {}' | sort
