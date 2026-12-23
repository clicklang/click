# An external definition of `isnan` is refused

GCC compiles a call to an external `int isnan(double)` as its builtin, even where
this file defines the function, so `f(2.0)` returns 0 and not 7.

```c filename=an_external_definition_of_isnan_is_refused.c
int isnan(double x) {
    return 7;
}

int f(double x) {
    return isnan(x);
}
```

```click
verifying "an_external_definition_of_isnan_is_refused.c";

int32 isnan(double x) {
    ensures result == 7;
}

int32 f(double x) {
    ensures result == 7;
}
```

```expect
fail: definition of `int isnan(double)` with external linkage is not supported
```
