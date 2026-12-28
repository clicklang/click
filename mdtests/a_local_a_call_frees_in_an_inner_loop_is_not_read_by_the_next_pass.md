# A local a call frees in an inner loop is not read by the next pass

The outer loop's next pass compares the pointer the inner loop freed last.

```c filename=t.c
void drop(int *p);
void make(int **out);
int f(void) {
    int i = 0;
    int j = 0;
    int u = 0;
    int *d = 0;
    while (i < 3) {
        u = d == 0;
        j = 0;
        while (j < 2) {
            make(&d);
            drop(d);
            j = j + 1;
        }
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "t.c";

extern void drop(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires p != 0;
}
extern void make(int32** out) {
    owns out[0..1];
    ensures out[0] != 0;
    produces out[0][0..1];
    produces allocation(out[0], 4);
}

int32 f() {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        maintain by {
            step_until(loop(1).entry);
            loop {
                invariant 0 <= i and i < 3;
                invariant 0 <= j and j <= 2;
                decreases 2 - j;
            }
        }
    }
}
```

```expect
fail: use of a pointer into a freed allocation
```
