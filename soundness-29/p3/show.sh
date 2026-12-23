show () 
{ 
    echo "=== $1";
    bash par.sh $1 $1;
    echo BYPASS;
    grep '^F.*pr=0' $1/out | cut -c1-200 | head -20;
    echo LOST;
    grep "^T.*base=0 pr=[1-9]" $1/out | cut -c1-300 | head -20;
    for b in "F.*base=0 pr=1" "F.*base=1 pr=1" "T.*pr=0" "T.*base=1 pr=1";
    do
        echo "$b $(grep -c "^$b" $1/out)";
    done
}
