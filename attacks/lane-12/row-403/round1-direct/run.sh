S=/tmp/claude-0/s/879229797255/scratchpad; export RUST_MIN_STACK=33554432
for b in "$@"; do ls *.click | sed 's/.click//' | xargs -P4 -I{} sh -c "timeout 100 $S/click$b verify {}.click > $b.{}.o 2>&1; echo {} \$?" | sort > $b.res; done
