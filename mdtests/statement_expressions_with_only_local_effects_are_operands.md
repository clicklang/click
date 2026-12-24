# A statement expression that changes nothing the other operand reads

An assignment to an unrelated local or to the body's own locals needs no order. The body is complete before its own value is used.

```c filename=order.c
#define min(a, b) ({ int _a = (a); int _b = (b); _a < _b ? _a : _b; })
int gx;
static int id(int a) { return a; }
int sum(int x, int y) { return gx + min(x, y); }
int own(void) { int x = 1; x = ({ x = 5; x; }); return x; }
int unrelated(void) { int a = 1; int b = 0; return a + ({ b = 2; b; }); }
int global(void) { int i = 3; return gx + id(i++); }
int pointee(int *q) { int *p = 0; return *({ p = q; p; }); }
```

```click
verifying "order.c";
int32 sum(int32 x, int32 y) {
    owns gx;
    requires gx == 1 and x == 2 and y == 3;
    ensures result == 3;
}
int32 own() { ensures result == 5; }
int32 unrelated() { ensures result == 3; }
int32 global() { owns gx; requires gx == 1; ensures result == 4; }
int32 pointee(int32* q) { views q[0..1]; requires q[0] == 7; ensures result == 7; }
```

```expect
pass
```
