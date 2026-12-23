# One independent side effect in an array initializer list

No other element reads what the call or the update changes.

```c filename=order.c
static int id(int a) { return a; }
int f(void) {
    int x = 3;
    int a[2] = { x, id(4) };
    int b[2] = { x++, 1 };
    return a[0] + a[1] + b[0] + x;
}
```

```click
verifying "order.c";
int32 f() { ensures result == 14; }
```

```expect
pass
```
