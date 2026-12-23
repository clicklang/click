# An external definition of `isinf` is refused

GCC compiles a call to an external `int isinf(double)` as its builtin, even where
this file defines the function, so `f(2.0)` returns 0 and not 7.

```c filename=an_external_definition_of_isinf_is_refused.c
int isinf(double x) {
    return 7;
}

int f(double x) {
    return isinf(x);
}
```

```click
verifying "an_external_definition_of_isinf_is_refused.c";

int32 isinf(double x) {
    ensures result == 7;
}

int32 f(double x) {
    ensures result == 7;
}
```

```expect
fail: definition of `int isinf(double)` with external linkage is not supported
```
