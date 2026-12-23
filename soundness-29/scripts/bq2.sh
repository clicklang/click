#!/bin/bash
until tail -1 /tmp/claude-0/s/559362094638/scratchpad/build.log | grep -q done; do sleep 5; done
exec /tmp/claude-0/s/559362094638/scratchpad/build.sh 7657 7658 7659 7661 7660 7656 7643
