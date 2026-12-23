# rsx.sh dir bins...
export S=/tmp/claude-0/s/559362094638/scratchpad; cd $S/p3/$1; shift; export BINS="$*"
one(){ d=$1; o=$d; for b in $BINS; do t=$(mktemp -d); cp -r $d/. $t; r=$(cd $t; CLICK_CHARON=/home/user/click/target/charon/debug/charon timeout 100 $S/bin/click-$b verify p.click 2>&1; echo "rc=$?"); o="$o $b=${r##*rc=}"; done; echo "$o $(echo "$r"|grep -v '^$\|refreshing\|baseline\|rc=\|error:$\|while check'|head -3|tr '\n' '|'|cut -c1-230)"; }
export -f one; ls -d [TF]_* | xargs -P3 -I{} bash -c 'one {}' | sort > out; cat out
