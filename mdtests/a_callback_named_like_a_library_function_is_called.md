# A callback named like a library function is called

A parameter hides the library function or macro of the same name, so each call
goes through the pointer and has the contract of the callback.

```c filename=a_callback_named_like_a_library_function_is_called.c
int32 through_free(void (*free)(int32*), int32 *p) {
    *p = 1;
    free(p);
    return *p;
}

int32 through_allocators(int32 (*malloc)(int32), int32 (*realloc)(int32, int32)) {
    int32 a = malloc(4);
    int32 b;
    b = realloc(a, 2);
    malloc(5);
    return a + b + malloc(1);
}

int32 through_isnan(int32 (*isnan)(double), double x) {
    return isnan(x);
}
```

```click
verifying "a_callback_named_like_a_library_function_is_called.c";

contract void SetsSeven(int32 *p) {
    owns *p;
    ensures *p == 7;
}

contract int32 One(int32 n) { ensures result == 1; }
contract int32 Two(int32 n, int32 m) { ensures result == 2; }
contract int32 Five(double x) { ensures result == 5; }

int32 through_free(void (*free)(int32*), int32 *p) {
    requires SetsSeven(free);
    owns *p;
    ensures result == 7;
}

int32 through_allocators(int32 (*malloc)(int32), int32 (*realloc)(int32, int32)) {
    requires One(malloc);
    requires Two(realloc);
    ensures result == 4;
}

int32 through_isnan(int32 (*isnan)(double), double x) {
    requires Five(isnan);
    ensures result == 5;
}
```

```expect
pass
```
