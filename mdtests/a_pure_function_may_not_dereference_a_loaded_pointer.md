# A pure function may not dereference a loaded pointer

An application of `fz` names the state of the block of `v` alone, so a store to
`i` would leave `fz(v)` the same term. The body `*(v[0])` is refused, like
`v[0][0]`.

```c filename=p.c
int f(void) {
    int i;
    int *v[1];
    i = 0;
    v[0] = &i;
    i = 1;
    return i;
}
```

```click
verifying "p.c";
function fz(v: int32**) -> int32 { *(v[0]) }
theorem out(v: int32**) { requires fz(v) == 0; ensures *(v[0]) == 0 by { reveal(fz(v)); close(); } }
int32 f() {
    ensures result == 7;
} by {
    step();
    step();
    step();
    step();
    have fz(v) == 0 by { reveal(fz(v)); close(); }
    step();
    apply(out(v));
    step_until(function.exit);
    close();
}
```

```expect
fail:pure function `fz` reads memory through a pointer not carried by its array parameter
```
