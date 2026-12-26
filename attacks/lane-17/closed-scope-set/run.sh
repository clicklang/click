#!/bin/bash
# usage: run.sh CLICK_BINARY [JOBS]
# Prints how many programs of each set the binary accepts, and lists them in
# true.accepted and false.accepted in the current directory.
b=$(realpath "$1"); j=${2:-4}; here=$(dirname "$(realpath "$0")"); out=$PWD
export RUST_MIN_STACK=33554432
for set in true false; do
  (cd "$here/$set" && ls *.click | xargs -P "$j" -I{} sh -c 'timeout 60 "$1" verify "$2" >/dev/null 2>&1; r=$?; [ $r = 124 ] && echo "timeout $2" >&2; [ $r = 0 ] && echo "$2"; true' _ "$b" {} | sort) > "$out/$set.accepted"
  echo "$set: accepts $(wc -l < "$out/$set.accepted") of $(ls "$here/$set"/*.click | wc -l)"
done
