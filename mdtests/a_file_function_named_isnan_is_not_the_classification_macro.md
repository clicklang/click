# A file function named `isnan` is not the classification macro

The function returns 5, a value the macro never has.

```c filename=a_file_function_named_isnan_is_not_the_classification_macro.c
static int32 isnan(double x) {
    return 5;
}

int32 f(double x) {
    return isnan(x);
}
```

```click
verifying "a_file_function_named_isnan_is_not_the_classification_macro.c";

int32 isnan(double x) {
    ensures result == 5;
}

int32 f(double x) {
    ensures result != 5;
}
```

```expect
fail: unclosed goal
```
