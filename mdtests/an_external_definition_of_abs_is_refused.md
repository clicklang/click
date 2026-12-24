# An external definition of `abs` is refused

GCC and Clang compile a call to an external `abs` as the library's, even where
this file defines the function, so `f(4)` returns 4 and not 7.

```c filename=an_external_definition_of_abs_is_refused.c
int abs(int x) {
    return x + 3;
}

int f(int x) {
    return abs(x);
}
```

```click
verifying "an_external_definition_of_abs_is_refused.c";

int32 abs(int32 x) {
    requires x == 4;
    ensures result == 7;
}

int32 f(int32 x) {
    requires x == 4;
    ensures result == 7;
}
```

```expect
fail: definition of `abs` with external linkage is not supported
```
