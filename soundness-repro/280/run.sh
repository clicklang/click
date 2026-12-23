#!/bin/bash
# usage: run.sh CLICK  (run in a copy of this directory)
"$1" capture t.click; "$1" verify t.click </dev/null | tail -1
ln -sfn other/x.h y.h
"$1" verify t.click </dev/null; echo "after the link moved: exit $?"
echo 'int f(void);int main(void){return f();}' > m.c; gcc -I. t.c m.c -o a; ./a; echo "gcc returns $?"
