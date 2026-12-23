#!/bin/bash
# after 7658 is built, restart the queue with 7654 next
until grep -q "7658" <(tail -2 /tmp/claude-0/s/559362094638/scratchpad/build.log); do sleep 2; done
kill $1; sleep 1; pkill -P $1; sleep 3
exec /tmp/claude-0/s/559362094638/scratchpad/build.sh 7654 7659 7661 7660 7656 7643
