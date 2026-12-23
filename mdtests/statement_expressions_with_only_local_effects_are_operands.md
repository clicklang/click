# A statement expression that changes only its own locals is an ordinary operand



```c filename=order.c
#define min(a, b) ({ int _a = (a); int _b = (b); _a < _b ? _a : _b; })
int gx;
int sum(int x, int y) { return gx + min(x, y); }
int own(void) { int x = 1; x = ({ x = 5; x; }); return x; }
```

```click
verifying "order.c";
int32 sum(int32 x, int32 y) {
    owns gx;
    requires gx == 1 && x == 2 && y == 3;
    ensures result == 3;
}
int32 own() { ensures result == 5; }
```

```expect
pass
```
