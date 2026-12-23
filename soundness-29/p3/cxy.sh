# cxy.sh <dir> <bin:exp> ... each .md with several binaries
export S=/tmp/claude-0/s/559362094638/scratchpad; cd $S/p3/$1; shift; export WS="$*"
one(){ n=$1; o="$n"; for w in $WS; do b=${w%%:*}; e=${w##*:}; mkdir -p t/$n/$b; cp $n.md t/$n/$b/; r=$(cd t/$n/$b; CLICK_CPP_EXPORTER=$S/exp/$e timeout 60 $S/bin/click-$b verify $n.md 2>&1); o="$o $b=$?"; done; echo "$o $(echo "$r" | grep -v '^$\|incremental\|error:$\|trusts\|refreshing' | head -2 | cut -c1-170 | tr '\n' '|')"; }
export -f one; ls [TF]_*.md | sed 's/.md//' | xargs -P4 -I{} bash -c 'one {}' | sort > out
