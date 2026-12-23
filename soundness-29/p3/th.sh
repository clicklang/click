# th.sh dir bins..: lone .click files
export S=/tmp/claude-0/s/559362094638/scratchpad; cd $S/p3/$1; shift; export BINS="$*"
ls [TF]_*.click | xargs -P4 -I{} sh -c 'o={}; for b in $BINS; do timeout 60 $S/bin/click-$b verify {} >o.$b.{} 2>&1; o="$o $?"; done; echo $o' | sort > out; awk '{k=substr($1,1,1); $1=""; c[k $0]++} END{for(i in c) print i, c[i]}' out | sort
