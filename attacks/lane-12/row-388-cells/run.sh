# run.sh BIN [jobs]: in a set dir; first verify captures
S=/tmp/claude-0/s/879229797255/scratchpad; export S B=$1 RUST_MIN_STACK=33554432 CLICK_CPP_EXPORTER=/home/user/click/target/cpp-exporter/click-cpp-exporter CLICK_CHARON=${CLICK_CHARON:-}
[ -n "$CLICK_CHARON" ] || unset CLICK_CHARON
cut -d' ' -f1 truth | xargs -P${2:-4} -I{} sh -c 'cd {}; r=1; for k in *.click; do timeout 200 $S/click$B verify $k > out.$B.$k 2>&1; r=$?; [ $r = 0 ] && break; done; echo {} $r' > res.$B
