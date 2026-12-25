# A static function named `free` is not the library `free`

The call runs the body in this file, which changes `calls`. The library
`free(0)` would do nothing.

```c filename=a_static_function_named_free_is_not_the_library_free.c
static int32 calls;

static void free(void *p) {
    calls = 1;
}

int32 f() {
    calls = 0;
    free(0);
    return calls;
}
```

```click
verifying "a_static_function_named_free_is_not_the_library_free.c";

int32 f() {
    owns calls;
    ensures result == 0;
}
```

```expect
fail: unclosed goal
```
