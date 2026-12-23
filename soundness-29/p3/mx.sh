export S=/tmp/claude-0/s/559362094638/scratchpad PR=$1; cd $S/p3/$2
one(){ cd $1; o="$1 want=$(cat want)"; for b in master2 $PR; do g=""; for v in 0 1 2 3 4 5 6 7 8 9 12 13; do timeout 30 $S/bin/click-$b verify v$v.click >o.$b.$v 2>&1 && g="$g,$v"; done; o="$o $b=[${g#,}]"; done; echo "$o $(grep -v '^$\|error:$\|search:$\|verified\|warning' o.$PR.0 | head -3 | cut -c1-120 | tr '\n' '|')"; }; export -f one
ls -d P_* | xargs -P4 -I{} bash -c 'one {}' | sort -V > out
