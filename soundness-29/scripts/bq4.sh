#!/bin/bash
until tail -1 /tmp/claude-0/s/559362094638/scratchpad/build.log | grep -q done; do sleep 5; done
exec /tmp/claude-0/s/559362094638/scratchpad/build.sh 7667 7669 7668 master2 b05b 7666 7665 7663 7662
