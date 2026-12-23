S=/tmp/claude-0/s/559362094638/scratchpad; cd /home/user/cx83; git checkout -q -f --detach refs/review/$1 || exit 1
CARGO_BUILD_JOBS=4 cargo build --release --bin click > $S/buildrel-$1.log 2>&1 && cp target/release/click $S/bin/click-rel$1; echo "$(date -u +%T) rel $1 $?" >> $S/build.log
