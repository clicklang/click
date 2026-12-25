# A store through a pointer to a hidden global keeps the local

`q` points to the global `g`, which the local `g` hides from its declaration
on. The store through `q` writes the global, so the local still holds 7.

```c filename=shadowed_global.c
int g = 1;
int f(void) {
    int *q = &g;
    int g = 7;
    *q = 3;
    return g;
}
```

```click
verifying "shadowed_global.c";

int32 f() {
    owns g;
    ensures result == 3;
}
```

```expect
fail: ensures result == 3
```
