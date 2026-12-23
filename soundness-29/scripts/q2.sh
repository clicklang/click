until tail -1 /tmp/claude-0/s/559362094638/scratchpad/build.log | grep -q done && ! pgrep -f 'bash build.sh 7681' >/dev/null; do sleep 5; done
bash /tmp/claude-0/s/559362094638/scratchpad/build.sh master3 7676 7673 7667 7669
