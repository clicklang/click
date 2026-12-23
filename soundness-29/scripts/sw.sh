#!/bin/bash
# sw.sh binary dirs...: verdict per dir
b=$1; shift; for d in "$@"; do echo "$d: $(timeout 90 $b verify $d/p.click 2>&1 | grep -v '^$\|incremental\|^tactic error\|^type error\|^  while\|^  note\|^ *C op' | head -${N:-3} | cut -c1-170 | tr '\n' '|')"; done
