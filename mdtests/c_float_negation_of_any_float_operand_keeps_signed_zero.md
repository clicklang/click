# C negation flips a float's sign whatever expression it applies to

C's unary minus on a float changes the sign, so `-0.0` is negative zero.
`0 - x` is a different operation: it is positive zero at positive zero. The
operand's type selects the operation, including a call result and a load
through a computed pointer.

```c filename=float_negation.c
double identity(double x) { return x; }
double negate_load(double *p) { return -*(p + 1); }
float negate_narrow_load(float *p) { return -*(1 + p); }
double negate_call(double x) { return -identity(x); }
int reciprocal_of_negated_zero(void) {
    double a[2] = {0.0, 0.0};
    double *p = a;
    return 1.0 / -*(p + 1) < 0.0;
}
int integer_load(int *p) { return -*(p + 1); }
```

```click
verifying "float_negation.c";

double identity(double x) { ensures result == x; }

double negate_load(double* p) {
    views p[0..2];
    ensures result == -p[1];
}

float negate_narrow_load(float* p) {
    views p[0..2];
    ensures result == -p[1];
}

double negate_call(double x) {
    ensures result == -x by { step(); step(); close(); }
}

int32 reciprocal_of_negated_zero() {
    ensures result == 1;
}

int32 integer_load(int32* p) {
    views p[0..2];
    requires p[1] == 7;
    ensures result == -7;
}
```

```expect
pass
```
