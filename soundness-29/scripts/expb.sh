S=/tmp/claude-0/s/559362094638/scratchpad; cd /home/user/cx88
for n in 7663 7672 master2ref; do r=refs/review/$n; [ $n = master2ref ] && r=d88f6c27; git checkout -q --detach $r && nice bash scripts/build-cpp-exporter.sh > $S/expb-$n.log 2>&1; echo "$n $? $(git rev-parse --short HEAD)" >> $S/expb.log; cp target/cpp-exporter/click-cpp-exporter $S/exp/$n; done; echo done >> $S/expb.log
