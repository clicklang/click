#!/usr/bin/env bash
# usage: run_all.sh <click binary> [NN | NN/case ...]
# Reports which false claims a click binary still verifies.
#   false   = false claim (or undefined behaviour): should be REFUSED once fixed
#   control = true claim: should verify
#   refuse  = nearby false claim that Click already refuses
# C++/Rust cases need CLICK_CPP_EXPORTER / CLICK_CHARON (defaulted to the builds in /home/user/click/target).
# Each case runs in a temporary copy, output in results/<label>/. Set LABEL to keep several runs.
R="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
[ -x "$1" ] || { echo "usage: $0 <click binary> [NN ...]" >&2; exit 2; }
BIN="$(realpath "$1")"; shift
export CLICK_CPP_EXPORTER="${CLICK_CPP_EXPORTER:-/home/user/click/target/cpp-exporter/click-cpp-exporter}"
export CLICK_CHARON="${CLICK_CHARON:-/home/user/click/target/charon/debug/charon}"
OUT="$R/results/${LABEL:-last}"; mkdir -p "$OUT"
open=0; closed=0; bad=0
while IFS=$'\t' read -r c k <&3; do
  if [ $# -gt 0 ]; then hit=; for a in "$@"; do case "$c" in "$a"|"$a"/*) hit=1;; esac; done; [ -n "$hit" ] || continue; fi
  w="$(mktemp -d)"; cp -r "$R/$c/." "$w/"; log="$OUT/${c//\//_}.log"
  if [ -x "$R/$c/run.sh" ]; then (cd "$w" && CLICK="$BIN" timeout 600 ./run.sh) >"$log" 2>&1; rc=$?
  else
    ( cd "$w"; if [ -f click.project.json ]; then timeout 600 "$BIN" capture t.click || { echo CAPTURE-FAILED; exit 90; }; fi
      f=t.click; [ -f t.md ] && f=t.md; timeout 600 "$BIN" verify $f ) >"$log" 2>&1; rc=$?
  fi
  rm -rf "$w"
  if [ $rc = 0 ]; then v=VERIFIES; elif [ $rc = 124 ]; then v=TIMEOUT; elif [ $rc = 101 ]; then v=PANIC; elif [ $rc = 90 ]; then v=refused-at-capture; else v=refused; fi
  note=
  case "$k:$v" in
    false:VERIFIES) note="<-- false claim still verifies"; open=$((open+1));;
    false:*) closed=$((closed+1));;
    control:VERIFIES|refuse:refused*) ;;
    *) note="?? unexpected for this kind"; bad=$((bad+1));;
  esac
  printf '%-34s %-8s %-18s %s\n' "$c" "$k" "$v" "$note"
done 3< "$R/cases.tsv"
echo "false claims still verifying: $open; false claims refused: $closed; unexpected controls: $bad"
