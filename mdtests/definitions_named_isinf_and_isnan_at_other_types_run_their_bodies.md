# Definitions named `isinf` and `isnan` that GCC does not replace run their bodies

GCC's builtins take a `double` and return an `int`. A static function, or an
external one with another parameter type, is called as written.

```c filename=definitions_named_isinf_and_isnan_at_other_types_run_their_bodies.c
static int isinf(double x) {
    return 7;
}

int isnan(float x) {
    return 5;
}

int f(double x, float y) {
    int first = isinf(x);
    return first + isnan(y);
}
```

```click
verifying "definitions_named_isinf_and_isnan_at_other_types_run_their_bodies.c";

int32 isinf(double x) {
    ensures result == 7;
}

int32 isnan(float x) {
    ensures result == 5;
}

int32 f(double x, float y) {
    ensures result == 12;
}
```

```expect
pass
```
