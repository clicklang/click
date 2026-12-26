# A separation does not outlive a store in an open body

`vec(n, d)` and `d[1]` are separate before the block. The store in the block
grows `vec(n, d)` over `d[1]`, so the earlier separation says nothing of it.

```c filename=outlive.c
int differ(int *p, int *q) { if (p == q) { return 1; } return 0; }
int f(int *n, int *d) { *n = 2; return differ(d + 1, d + 1); }
```

```click
verifying "outlive.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; fact *n >= 0; }

int32 differ(int32* p, int32* q) {
    requires separate(memory(*p), memory(*q));
    ensures result == 0;
}

int32 f(int32* n, int32* d) {
    owns vec(n, d);
    consumes d[1..2];
    requires *n == 1;
    ensures result == 0;
} by {
    have separate(vec(n, d), memory(d[1..2]));
    with(vec(n, d)) { step(); }
    have separate(vec(n, d), memory(d[1..2]));
    unfold(vec(n, d));
    have separate(memory(d[1..2]), memory(d[1..2]));
    fold(vec(n, d));
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(vec(n, d), memory(d[1..2]))`
```
