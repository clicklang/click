S=/tmp/claude-0/s/559362094638/scratchpad
while pgrep -f "$S/build.sh 7646 7647 b22l" >/dev/null && ! grep -q " 7647 " <(tail -3 $S/build.log); do sleep 2; done
p=$(pgrep -f "$S/build.sh 7646 7647 b22l"); [ -n "$p" ] && { c=$(pgrep -P $p); kill $p; for x in $c; do pkill -P $x; kill $x; done; sleep 3; }
exec $S/build.sh 7648 7642 b22l 7649
