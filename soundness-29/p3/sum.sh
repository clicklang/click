# sum.sh pr dir: summary
o=$2/out; echo "PR accepts F:"; grep "^F.*pr=0" $o|cut -c1-70; echo "T ok: $(grep "^T.*pr=0" $o | sed 's/ .*//' | tr '\n' ' ')"; echo "F base ok $(grep -c '^F.*base=0' $o)/$(grep -c ^F $o)"; echo LOST; grep "^T.*base=0 pr=1" $o | cut -c1-220; echo "both refuse:"; grep "^T.*base=1 pr=1" $o | cut -c1-200
