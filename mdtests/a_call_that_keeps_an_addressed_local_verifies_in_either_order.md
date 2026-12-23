# A call that keeps an addressed local may stand beside a read of it

The contract, here the inlined body, shows that the call leaves `x` unchanged, so
both orders give one value.

```c filename=order.c
static int id(int a) { return a; }
static int get(int *p) { return *p; }
int after(void) { int x = 1; get(&x); return x + id(2); }
int through(void) { int x = 1; return x + get(&x); }
int in_loop(void) {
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
int32 after() { ensures result == 3; }
int32 through() { ensures result == 2; }
int32 in_loop() { ensures result == 3; }
```

```expect
pass
```
