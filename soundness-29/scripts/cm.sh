S=/tmp/claude-0/s/559362094638/scratchpad; export S CLICK_CHARON=/home/user/click/target/charon/debug/charon
: > $S/ms.lst
for d in 7631 7631r 7634 7627 7627b 7627c 7628 7628b 7628c 7628e 7635 7626 7640 7638 7638b 7638c 7639 7639b 7636 7632 7637 7633 7633d b03m 7645 7645b 7645t; do p=$(echo $d | sed 's/[a-z]$//'); [ $d = b03m ] && p=b03l; for c in $S/p3/$d/[TF]_*/; do f=p.click; [ -f $c/t.click ] && f=t.click; echo "${c%/} $f $p"; done; done >> $S/ms.lst
cd $S
for l in mm mt ms ma; do nice -n 10 bash mm.sh < $l.lst > cm.$l.out 2>&1; echo "$(date -u +%T) $l done" >> cm.log; done
