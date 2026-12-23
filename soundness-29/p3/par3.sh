# par3.sh pr dir [ref]: master2 (or ref) & pr
S=/tmp/claude-0/s/559362094638/scratchpad; export S PR=$1 B=${3:-master2}; cd $S/p3/$2
ls -d [TF]_* | xargs -P4 -I{} sh -c 'cd {}; for b in $B $PR; do timeout 40 $S/bin/click-$b verify p.click >o.$b 2>&1; echo $? >r.$b; done; echo "{} base=$(cat r.$B) pr=$(cat r.$PR) [$(cat e 2>/dev/null)] $(grep -v "^$\|error:$\|could not record\|search:$\|verified" o.$PR | head -2 | cut -c1-150 | tr "\n" "|")"' | sort > out
