# A resource cannot own a range through a pointer it does not hold

The range form of `resource_base_reads_a_pointer_it_does_not_own_rejected.md`.
A `fact` in the same body does not make the base readable.

```c filename=repoint.c
void grow(int **pp, int *r) { *pp = r; r[0] = 7; }

int witness(int **pp, int *r) { r[0] = 5; grow(pp, r); return r[0]; }

int run(void) {
    int a = 0;
    int r = 0;
    int *p = &a;
    int t = witness(&p, &r);
    return t;
}
```

```click
resource tgt(pp: int32**) {
    owns pp[0][0..1];
    fact 0 == 0;
}

verifying "repoint.c";

void grow(int32** pp, int32* r) {
    owns *pp;
    consumes tgt(pp);
} by {
    step();
    unfold(tgt(pp));
    step_until(function.exit);
    close();
}

int32 witness(int32** pp, int32* r) {
    owns *pp;
    consumes *(*pp);
    owns r[0..1];
    ensures result == 5;
} by {
    step();
    fold(tgt(pp));
    step();
    step_until(function.exit);
    close();
}

int32 run() {
    ensures result == 5;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: resource `tgt` base reads `pp[0]` without a covering contained memory resource
```
