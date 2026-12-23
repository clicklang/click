# tt.sh pr : in dir of T*/F*, base vs PR
S=/tmp/claude-0/s/559362094638/scratchpad
for d in [TF]_*; do o="$d"; for b in base $1; do timeout 60 $S/bin/click-$b verify $d/p.click > $d/o.$b 2>&1; o="$o $b=$?"; done; echo "$o $(grep -v '^$\|error:$\|could not\|search:$\|baseline\|verified' $d/o.$1 | head -2 | cut -c1-190 | tr '\n' '|')"; done
