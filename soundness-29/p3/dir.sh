# directory runs: false contract for g placed where the walk skips it
S=/tmp/claude-0/s/559362094638/scratchpad; W=$S/p3/7656; mkdir -p $W; cd $W
mk(){ # name libdir importpath
 mkdir -p $1/$2; echo 'int g(int x) { return 1; }' > $1/$2/g.c; printf 'verifying "g.c";\nint32 g(int32 x) { ensures result == 2; }\n' > $1/$2/g.click
 printf 'int g(int x);\nint f(int x) { return g(x); }\n' > $1/f.c; printf 'verifying "f.c";\nimport "%s";\nint32 f(int32 x) { ensures result == 2; }\n' "$3" > $1/f.click; }
# two-step import: f -> h (declares nothing) -> .lib/g
# theorem lie in hidden module
mkdir -p thm/.lib; printf 'theorem bad() { ensures 0 == 1 by { close(); } }\n' > thm/.lib/t.click; echo 'int f(int x) { return x; }' > thm/f.c; printf 'verifying "f.c";\nimport ".lib/t.click";\nint32 f(int32 x) { ensures result == 7; } by { apply(bad()); step_until(function.exit); close(); }\n' > thm/f.click
# true control
for d in */; do d=${d%/}; case $d in *_ext) continue;; esac; echo "== $d"; for b in master2 7656; do for t in . f.click; do (cd $d; timeout 60 $S/bin/click-$b verify $t > ../$d.$b.$(basename $t).out 2>&1; echo "  $b $t $? $(grep -v '^$' ../$d.$b.$(basename $t).out | grep -iE 'assum|error|fail|import|unverif' | head -2 | cut -c1-150 | tr '\n' '|')"); done; done; done
