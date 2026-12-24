# A file function named like a library operation runs its own body

A static `free` and the functions named like floating classification macros
are the ones this file defines.

```c filename=a_file_function_named_like_a_library_operation_runs_its_own_body.c
static int32 calls;

static void free(void *p) {
    calls = calls + 1;
}

static int32 iszero(double x) {
    return 7;
}

static int32 isnan(double x) {
    return 5;
}

int32 count_free() {
    calls = 0;
    free(0);
    return calls;
}

int32 classify(double x) {
    int32 zero = iszero(x);
    return zero + isnan(x);
}
```

```click
verifying "a_file_function_named_like_a_library_operation_runs_its_own_body.c";

int32 isnan(double x) {
    ensures result == 5;
}

int32 count_free() {
    owns calls;
    ensures result == 1;
}

int32 classify(double x) {
    ensures result == 12;
}
```

```expect
pass
```
