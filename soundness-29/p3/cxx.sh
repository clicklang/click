# cxx.sh <pr> <dir>
export S=/tmp/claude-0/s/559362094638/scratchpad PR=$1; cd $S/p3/$2
one(){ n=$1; o="$n"; for w in master2 $PR; do x=$w; [ $w = master2 ] && x=master2ref; mkdir -p t/$n/$w; cp -r interfaces $n.md t/$n/$w/ 2>/dev/null; r=$(cd t/$n/$w; CLICK_CPP_EXPORTER=$S/exp/$x timeout 60 $S/bin/click-$w verify $n.md 2>&1); o="$o $w=$?"; done; sed -n '/^```cpp/,/^```$/p' $n.md | grep -v '```' > t/$n/s.cpp; /usr/lib/llvm-19/bin/clang++ -std=c++20 -w -fsyntax-only t/$n/s.cpp 2>/dev/null || o="$o CLANGERR"; echo "$o $(echo "$r" | grep -v '^$\|incremental\|while check\|could not\|error:$\|refreshing\|trusts' | head -2 | cut -c1-190 | tr '\n' '|')"; }
export -f one; ls [TF]_*.md | sed 's/.md//' | xargs -P4 -I{} bash -c 'one {}' | sort > out; cut -c1-330 out
