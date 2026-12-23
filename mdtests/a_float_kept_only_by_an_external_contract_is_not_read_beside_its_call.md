# A float kept only by an external contract is not read beside its call

This program is correct: `keep` promises `x` its old value. Click does not follow
a float read across the call to the value stored before it, as it does an integer
read, so it cannot show that `x` is unchanged and refuses the program.

```c filename=order.c
int keep(float *p);
int f(void) {
    float x = 2.0f;
    float *q = 0;
    int r = 0;
    int i;
    for (i = 0; i < 2; i++) {
        if (i == 1) { r = (x < 3.0f) + keep(q); }
        q = &x;
    }
    return r;
}
```

```click
verifying "order.c";
extern int keep(float *p) {
    owns p[0];
    ensures p[0] == old(p[0]);
    ensures result == 1;
}
int32 f() { ensures result == 2; }
```

```expect
fail: the call leaves `x`, read in the other operand, unchanged
```
