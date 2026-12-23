# list lines: <dir> <file> <refbin>; prints dir ref=rc master=rc
S=/tmp/claude-0/s/559362094638/scratchpad; export S CLICK_CHARON=/home/user/click/target/charon/debug/charon
xargs -P4 -L1 bash -c 't=$(mktemp -d); cp -r $0/. $t; cd $t; o="$0"; for b in $2 allopen; do rm -rf .click; timeout 60 $S/bin/click-$b verify $1 >o.$b 2>&1; o="$o $b=$?"; done; echo "$o $(grep -v "^$\|error:$\|search:$\|verified" o.allopen | head -2 | cut -c1-140 | tr "\n" "|")"; cd /; rm -rf $t'
