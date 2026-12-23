#!/bin/bash
until tail -1 /tmp/claude-0/s/559362094638/scratchpad/build.log | grep -q done; do sleep 5; done
exec /tmp/claude-0/s/559362094638/scratchpad/build.sh 7676 7673 7670 7672
