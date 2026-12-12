# A contract naming a body call's result is refused

A function's contract is checked at its exit, where `statement(1).result`,
the result of the call that initializes `y`, has no recorded value. The
contract is refused. Elaboration still types the result from the program, at
`y`'s declared `int`, before any execution.

```c filename=f.c
int g(int x) { return x; }
int f(int x) {
    int y = g(x);
    return y;
}
```

```click
verifying "f.c";

int32 g(int32 x) {
    ensures result == x;
}

int32 f(int32 x) {
    ensures result == statement(1).result;
}
```

```expect
fail: `statement(1).result` has no recorded non-void result at this region's exit
```
