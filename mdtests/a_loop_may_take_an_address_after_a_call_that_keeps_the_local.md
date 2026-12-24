# A loop may take an address after a call that keeps the local

The callee, here inlined, leaves `x` unchanged, so both orders give one value.

```c filename=order.c
static int id(int a) { return a; }
static int get(int *p) { return *p; }
int f(void) {
    int x = 1;
    int i = 0;
    int r = 0;
    while (i < 2) {
        if (i == 1) { r = x + id(2); }
        get(&x);
        i++;
    }
    return r;
}
```

```click
verifying "order.c";
int32 f() { ensures result == 3; }
```

```expect
pass
```
