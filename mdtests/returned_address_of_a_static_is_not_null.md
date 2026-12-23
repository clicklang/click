# The returned address of a static local is not null

A static object outlives the call, so its address stays usable.

```c filename=t.c
int *g(void) {
    static int x;
    return &x;
}
int f(void) {
    int *p = g();
    return p != 0;
}
```

```click
verifying "t.c";

int32* g() {
    ensures result != 0;
}

int32 f() {
    ensures result == 1;
}
```

```expect
pass
```
