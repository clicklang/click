[ -x /tmp/claude-0/s/559362094638/scratchpad/bin/click-$1 ] || { echo "no binary for $1"; exit 1; }
# go.sh pr : run on base and PR binary; compare
S=/tmp/claude-0/s/559362094638/scratchpad; cd $S/p3/$1; $S/tf.sh $S/bin/click-base >/dev/null; for d in T* F*; do mv $d/out $d/out.base; done; cp res res.base; $S/tf.sh $S/bin/click-$1 >/dev/null
join res.base res | awk -v p=$1 '/^F/{f++; if($2==0)fb=fb" "$1; if($3==0)fp=fp" "$1} /^T/{t++; if($2!=0)tb++; if($2==0&&$3!=0)nr=nr" "$1; if($2!=0&&$3==0)nw=nw" "$1; if($3!=0)rr=rr" "$1} END{print "== "p" F="f" T="t; print " master accepts false:"fb; print " PR accepts false:"fp; print " newly refused true:"nr; print " newly verified true:"nw; print " true still refused:"rr}'
