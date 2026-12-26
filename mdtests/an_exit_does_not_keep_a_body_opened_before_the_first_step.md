# An exit does not keep a body opened before the first step

`buf(p)` owns `a[0]`, so the two are not separate. The proof opens `buf(p)`
before the function's first step and gives it back. The caller held `buf(p)`,
not its body, so the exit returns one owner of `a[0]`, not two.

```c filename=t.c
struct s { int *d; int n; };
void nop(void);
void f(struct s *p, int *a) {
    nop();
    while (1) { nop(); break; }
    nop();
}
```

```click
verifying "t.c";

resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }

extern void nop() { ensures 0 == 0; }

void f(struct s* p, int32* a) {
    owns buf(p);
    requires aligned(p, 8);
    requires p->d == a;
    requires p->n == 1;
    ensures separate(buf(p), memory(a[0]));
} by {
    with (buf(p)) { step(); }
    loop {
        decreases 0;
        owns buf(p);
        maintain by { with (buf(p)) { step(); } step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures separate(buf(p), memory(a[0]))` failed
```
