# A predicate that dereferences a loaded pointer ends at a store

`*(v[0])` reads `i`, which lies outside the block of `v`. The store to `i` ends
`Z(v)`, so `out(v)` cannot carry the old zero past it.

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
predicate Z(v: int32**) { *(v[0]) == 0 }
theorem out(v: int32**) { requires Z(v); ensures *(v[0]) == 0 by { reveal(Z(v)); close(); } }
int32 f() {
    ensures result == 7;
} by {
    step();
    step();
    step();
    step();
    have Z(v) by { reveal(Z(v)); close(); }
    step();
    apply(out(v));
    step_until(function.exit);
    close();
}
```

```expect
fail:apply(out(v))
```
