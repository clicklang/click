#!/usr/bin/env bash
# usage: native.sh [NN|NN/case ...]  compiles and runs the programs of the false claims
R="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"; T="$(mktemp -d)"; LL=/opt/LLVM-19.1.7-Linux-X64/bin
while IFS=$'\t' read -r c k <&3; do
  if [ $# -gt 0 ]; then hit=; for a in "$@"; do case "$c" in "$a"|"$a"/*) hit=1;; esac; done; [ -n "$hit" ] || continue; fi
  D="$R/$c"
  one() { local tag="$1"; shift; if "$@" -o "$T/x" >"$T/cc.log" 2>&1; then out="$(cd $T; (timeout 60 ./x) 2>&1 | grep -v '^$' | grep -E 'claim|=|ERROR|runtime error|[a-z]' | head -${LINES_MAX:-2} | cut -c1-150; echo "rc=${PIPESTATUS[0]}")"; else out="COMPILE FAIL $(grep -m1 error $T/cc.log)"; fi; printf '%-12s %-14s %s\n' "$c" "$tag" "$(echo $out)"; }
  if [ -f "$D/native_only.cc" ]; then for o in 0 2; do one "clang19-O$o" $LL/clang++ -std=c++20 -w -O$o "$D/native_only.cc"; done
  elif [ -f "$D/main.c" ]; then
    { echo '#include "'$D'/t.c"'; cat "$D/main.c"; } > "$T/m.c"
    P=(-w -include "$R/tools/prelude.h" "$T/m.c" -lm -pthread)
    for o in 0 1 2; do one "gcc-O$o" gcc -O$o "${P[@]}"; done; one clang-O0 clang -O0 "${P[@]}"; one clang-O2 clang -O2 "${P[@]}"
    one gcc-asan+ub gcc -O0 -g -fsanitize=address,undefined "${P[@]}"
    one clang19-msan $LL/clang -O0 -g -fsanitize=memory "${P[@]}"
  elif [ -f "$D/main.cc" ]; then
    { echo '#include <cstdio>'; echo '#include "'$D'/t.cpp"'; cat "$D/main.cc"; } > "$T/m.cc"
    if grep -q '<span>' "$D/t.cpp"; then for o in 0 2; do one "g++-O$o" g++ -std=c++20 -w -O$o "$T/m.cc"; done
    else for o in 0 1 2; do one "clang19-O$o" $LL/clang++ -std=c++20 -w -O$o -funsigned-char -fno-strict-aliasing "$T/m.cc"; done
      one clang19-asan $LL/clang++ -std=c++20 -w -O0 -g -fsanitize=address,undefined "$T/m.cc"; fi
  elif [ -f "$D/main.rsx" ]; then
    { cat "$D/lib.rs" "$D/main.rsx"; } > "$T/m.rs"; one rustc rustc --edition 2021 -A warnings "$T/m.rs"; one rustc-O rustc -O --edition 2021 -A warnings "$T/m.rs"
  elif [ -f "$D/m_native.cc" ]; then one clang19-O0 $LL/clang++ -std=c++20 -w "$D"/*.cc "$D"/*.cpp
  fi
done 3< <(grep -P '\tfalse$' "$R/cases.tsv")
rm -rf "$T"
