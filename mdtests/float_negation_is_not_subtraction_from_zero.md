# Float negation is not subtraction from zero

`0.0 - 0.0` is `0.0`, but the negation of a call returning `0.0` is `-0.0`.

```c filename=negate.c
static double zero(void) { return 0.0; }
int negated_call(void) {
    double r = -zero();
    return 1.0 / r < 0.0;
}
```

```click
verifying "negate.c";
int32 negated_call() { ensures result == 0; }
```

```expect
fail: left side evaluated to 1, right side evaluated to 0
```
