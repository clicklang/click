# A called function reads its own local through a pointer

The accepted twin of
`a_pointer_to_a_called_functions_local_is_refused_without_caller_locals.md`.
The second call declares the local again after the first call ended it.

```c filename=callee_local.c
static int g(int a) {
    int v = a;
    int *p = &v;
    *p = *p + 1;
    return v;
}

int f(void) {
    if (g(1) != 2) return 0;
    return g(2);
}
```

```click
verifying "callee_local.c";

int f() { ensures result == 3; }
```

```expect
pass
```
