S=/tmp/claude-0/s/559362094638/scratchpad; f=$1; o=$f; d=$(dirname $f)
for b in master6 b16v; do w=$S/tr16r/$b/$(echo $d | tr / _); mkdir -p $w; cp -r $S/tr16/$d/. $w/; (cd $w; CLICK_CHARON=/home/user/click/target/charon/debug/charon timeout 110 $S/bin/click-$b verify $(basename $f) > $S/tvo/rs.$(basename $f).$b 2>&1); o="$o $?"; done; echo $o
