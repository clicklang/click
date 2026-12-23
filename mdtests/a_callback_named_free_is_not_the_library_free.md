# A callback named `free` is not the library `free`

The callback may write through a pointer it holds, so without a contract for
it the call proves nothing about `*p`. The library `free(0)` would do nothing.

```c filename=a_callback_named_free_is_not_the_library_free.c
int32 f(void (*free)(int32*), int32 *p) {
    *p = 1;
    free(0);
    return *p;
}
```

```click
verifying "a_callback_named_free_is_not_the_library_free.c";

int32 f(void (*free)(int32*), int32 *p) {
    owns *p;
    ensures result == 1;
}
```

```expect
fail: no contract fact for the function pointer `free`
```
