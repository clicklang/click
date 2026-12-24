# C negation of a float load is not subtraction from zero

The load is positive zero, so its negation is negative zero.

```c filename=float_negation.c
double negate(double *p) { return -*(p + 1); }
```

```click
verifying "float_negation.c";

double negate(double* p) {
    views p[0..2];
    requires p[1] == float64_from_bits(0u64);
    ensures result == float64_from_bits(0u64) by {
        step();
        rewrite(p[1], float64_from_bits(0u64));
        close();
    }
}
```

```expect
fail: left side evaluated to -old(p[1])
```
