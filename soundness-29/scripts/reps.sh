#!/bin/bash
cd /tmp/claude-0/s/559362094638/scratchpad/repro/soundness-repro
for n in 7655 7657 7658 7659 7661 7660 7656 7667 7669 7668 master2; do until [ -x /tmp/claude-0/s/559362094638/scratchpad/bin/click-$n ]; do sleep 20; done; LABEL=$n nice -n 19 bash run_all.sh /tmp/claude-0/s/559362094638/scratchpad/bin/click-$n > /tmp/claude-0/s/559362094638/scratchpad/rep-$n.out 2>&1; done
