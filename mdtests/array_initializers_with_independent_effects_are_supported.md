# Independent side effects in an array initializer list

No element reads or updates what another changes. Two calls are checked in
element order only.

```c filename=order.c
static int id(int a) { return a; }
int f(void) {
    int x = 3;
    int a[2] = { x, id(4) };
    int b[2] = { x++, 1 };
    return a[0] + a[1] + b[0] + x;
}
int calls(void) { int a[2] = { id(1), id(2) }; return a[0] + a[1]; }
int mixed(void) { int i = 1; int a[2] = { i++, id(3) }; return a[0] + a[1] + i; }
int updates(void) { int i = 0; int j = 5; int a[2] = { i++, j++ }; return a[0] + a[1] + i + j; }
```

```click
verifying "order.c";
int32 f() { ensures result == 14; }
int32 calls() { ensures result == 3; }
int32 mixed() { ensures result == 6; }
int32 updates() { ensures result == 12; }
```

```expect
pass
```
