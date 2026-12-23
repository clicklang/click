# corp.sh <binA> <binB> : all [TF]_ cases with p.click/t.click under p3; one line each
export S=/tmp/claude-0/s/559362094638/scratchpad A=$1 B=$2 CLICK_CHARON=/home/user/click/target/charon/debug/charon
cd $S/p3; one(){ d=$1; f=p.click; [ -f $d/t.click ] && f=t.click; [ -f $d/$f ] || exit 0; t=$(mktemp -d); cp -r $d/. $t; cd $t; o=$d; for b in $A $B; do timeout 60 $S/bin/click-$b verify $f >o.$b 2>&1; o="$o $b=$?"; done; echo "$o $(grep -v '^$\|error:$\|search:$\|verified\|warning' o.$B | head -2 | cut -c1-150 | tr '\n' '|')"; }; export -f one
find . -maxdepth 2 -type d -name "${3:-[TF]_*}" | sort | nice -n 15 xargs -P3 -I{} bash -c 'one {}' > $S/corp.$A.$B.out 2>/dev/null; echo done >> $S/corp.$A.$B.out
