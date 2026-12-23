S=/tmp/claude-0/s/559362094638/scratchpad; cd /home/user/rv
while pgrep -f "$S/build.sh" >/dev/null; do sleep 3; done
bash $S/build.sh "$@"
