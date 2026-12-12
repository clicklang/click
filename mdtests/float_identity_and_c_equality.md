# Exact float identity and C equality are separate

```c filename=float_identity_and_c_equality.c
int equal32(float x, float y) { return x == y; }
int unequal64(double x, double y) { return x != y; }
```

```click
verifying "float_identity_and_c_equality.c";

int32 equal32(float x, float y) {
    requires ieee_eq(x, y);
    ensures result == 1;
}

int32 unequal64(double x, double y) {
    requires not ieee_eq(x, y);
    ensures result == 1;
}

theorem rewrite_float(x: float, y: float) {
    requires y == x;
    ensures (x + float32_from_bits(0x3f800000)) as float
         == (y + float32_from_bits(0x3f800000)) as float by {
        rewrite(x, y);
        close();
    }
}

function fixed_nan(x: double) -> double {
    float64_from_bits(0x7ff8000000000123)
}

theorem reveal_nan(x: double) {
    ensures isnan(fixed_nan(x)) by {
        reveal(fixed_nan(x));
        rewrite(fixed_nan(x), float64_from_bits(0x7ff8000000000123));
        close();
    }
}
```

```expect
pass
```
