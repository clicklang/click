b=$1; msg(){ grep -vE '^ *$|assum|baseline' $b.$1.o | head -4 | tr '\n' ' '|cut -c1-${2:-230}; }
echo "STALE ACCEPTED:"; grep "_S 0" $b.res; echo "V REFUSED:"; for t in $(grep -E "_V [^0]" $b.res | cut -d' ' -f1); do echo "$t: $(msg $t)"; done
echo "S refused for another reason:"; for t in $(grep -E "_S [^0]" $b.res | cut -d' ' -f1); do grep -q "comparison of a new allocation" $b.$t.o || echo "$t: $(msg $t 160)"; done; echo "CORRECT REFUSED:"; for t in $(grep "^c_" $b.res | grep -v " 0" | cut -d' ' -f1); do echo "$t: $(msg $t)"; done
