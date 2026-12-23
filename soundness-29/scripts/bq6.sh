#!/bin/bash
until sleep 15; tail -1 /tmp/claude-0/s/559362094638/scratchpad/build.log | grep -q done; do sleep 5; done
exec /tmp/claude-0/s/559362094638/scratchpad/build.sh b03f
