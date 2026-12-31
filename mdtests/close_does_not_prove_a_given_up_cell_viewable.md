# A cell given up by a call is not viewable after it

`drop` took `p[0..1]` and may have freed it. That the cell was viewable at
entry does not make it viewable now.

```c filename=t.c
void drop(int *p);
int f(int *p) {
    drop(p);
    return 1;
}
```

```click
verifying "t.c";
extern void drop(int32* p) {
    consumes p[0..1];
}
int32 f(int32* p) {
    consumes p[0..1];
    ensures 0 == 0;
} by {
    have viewable(p[0..1]) by { close(); }
    step();
    have viewable(p[0..1]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: no checked source proof was constructed for `viewable(p[0..1])`
```
