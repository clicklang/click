S=/tmp/claude-0/s/559362094638/scratchpad; W=$S/p3/7656x; mkdir -p $W; cd $W
mk(){ mkdir -p $1/$(dirname $2) ; echo 'int g(int x) { return 1; }' > $1/$(dirname $2)/g.c; printf 'verifying "g.c";\nint32 g(int32 x) { ensures result == 2; }\n' > $1/$2; printf 'int g(int x);\nint f(int x) { return g(x); }\n' > $1/f.c; printf 'verifying "f.c";\nverifying "%s/g.c";\nimport "%s";\nint32 f(int32 x) { ensures result == 2; }\n' "$(dirname $2)" "$2" > $1/f.click; }
mk inc g.inc; mk noext lib/g; mk uc g.CLICK; mk incl .lib/g.txt; mk md g.md; mk dotclick .click
mk ro .lib/g.click; mk git .lib/g.click
(cd git; [ -d .git ] || { git init -q; git add -A -f; git -c user.name=x -c user.email=x@example.invalid commit -qm a; })
for d in inc noext uc incl md dotclick; do for b in master2 7656; do (cd $d; timeout 60 $S/bin/click-$b verify . > ../o 2>&1; echo "$d $b $? $(grep -v '^$' ../o | grep -iE 'fail|error|assum' | head -2 | cut -c1-140 | tr '\n' '|')"); done; done
cd git; for b in master2 7656; do for a in "verify --changed-since HEAD ." "verify --changed-since HEAD" "audit ." "verify ."; do timeout 60 $S/bin/click-$b $a > ../o 2>&1; echo "git $b $a: $? $(grep -v '^$' ../o | head -3 | cut -c1-130 | tr '\n' '|')"; done; done
