# Float negation of any operand gives negative zero

`-e` flips the sign of a floating value, so the negation of `0.0` is `-0.0`,
whose reciprocal is negative infinity. This holds whatever expression supplies
the operand: a call, or a load through a computed or nested pointer.

```c filename=negate.c
static double zero(void) { return 0.0; }
int negated_call(void) {
    double r = -zero();
    return 1.0 / r < 0.0;
}
int negated_load(void) {
    double a[2] = {0.0, 0.0};
    double *p = a;
    double r = -*(p + 1);
    return 1.0 / r < 0.0;
}
int negated_nested_load(void) {
    double a = 0.0;
    double *p = &a;
    double **q = &p;
    double r = -**q;
    return 1.0 / r < 0.0;
}
```

```click
verifying "negate.c";
int32 negated_call() { ensures result == 1; }
int32 negated_load() { ensures result == 1; }
int32 negated_nested_load() { ensures result == 1; }
```

```expect
pass
```
