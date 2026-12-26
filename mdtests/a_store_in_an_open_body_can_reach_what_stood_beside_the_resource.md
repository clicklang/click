# A store in an open body can reach what stood beside the resource

`vec(n, d)` owns `d[0..*n]`. The store grows it over `d[1]`, which was held
beside it when the block began. Inside the block nothing then separates the two.

```c filename=grow.c
int differ(int *p, int *q) { if (p == q) { return 1; } return 0; }
int f(int *n, int *d, int *slot) { *n = 2; return differ(slot, slot); }
```

```click
verifying "grow.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; fact *n >= 0; }

int32 differ(int32* p, int32* q) {
    requires separate(memory(*p), memory(*q));
    ensures result == 0;
}

int32 f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    consumes d[1..2];
    requires *n == 1;
    requires slot == &d[1];
    ensures result == 0;
} by {
    with(vec(n, d)) {
        step();
        have separate(vec(n, d), memory(*slot));
    }
    unfold(vec(n, d));
    have separate(memory(d[1..2]), memory(d[1..2]));
    fold(vec(n, d));
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(vec(n, d), memory(slot[0..1]))`
```
