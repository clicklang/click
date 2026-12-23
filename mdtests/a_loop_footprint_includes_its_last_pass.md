# A loop's footprint includes the writes of its last pass

`f` returns 7. The only write to `p[0]` in the loop is on the pass that leaves it,
so the loop's footprint is not separate from `p[0]`.

```c filename=last_pass.c
extern int32* fresh(void);
extern void drop(int32* p);
int32 f(void) {
    int32* p;
    int32 r;
    int32 i;
    p = fresh();
    p[0] = 1;
    i = 0;
    while (i < 2) {
        if (i == 1) { p[0] = 7; }
        i = i + 1;
    }
    r = p[0];
    drop(p);
    return r;
}
```
```click
verifying "last_pass.c";
extern int32* fresh() { produces result[0..1]; }
extern void drop(int32* p) { consumes p[0..1]; }
int32 f() {
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    have separate(loop(0).footprint, memory(p[0..1])) by close();
    have p[0] == at(loop(0).entry, p[0]) by close();
    have p[0] == 1 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(loop(0).footprint, memory(p[0..1]))`
```
