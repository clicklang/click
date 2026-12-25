# A callback named `isnan` is not the classification macro

The callback may return any `int32`, not only 0 or 1.

```c filename=a_callback_named_isnan_is_not_the_classification_macro.c
int32 f(int32 (*isnan)(double), double x) {
    return isnan(x);
}
```

```click
verifying "a_callback_named_isnan_is_not_the_classification_macro.c";

int32 f(int32 (*isnan)(double), double x) {
    ensures result == 0 or result == 1;
}
```

```expect
fail: cannot verify call through function pointer `isnan`
```
