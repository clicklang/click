# Updates that a sequence point separates from the assignment

A call, `&&` and the condition of `?:` finish their operand first. An update of another object needs no order.

```c filename=order.c
static int id(int a) { return a; }
struct s { int a; };
int gx;
int call(void) { int x = 1; x = id(x++) + 1; return x; }
int both(void) { int x = 1; x = x++ && 1; return x; }
int choose(void) { int x = 1; x = x++ ? 7 : 8; return x; }
int store(void) {
    int a[2] = {0, 0};
    int n = 0;
    int *q = &n;
    a[n++] = 5;
    return a[0] + *q;
}
int member(struct s *p) { gx = p->a = 3; return gx; }
```

```click
verifying "order.c";
int32 call() { ensures result == 2; }
int32 both() { ensures result == 1; }
int32 choose() { ensures result == 7; }
int32 store() { ensures result == 6; }
int32 member(struct s* p) { owns gx; owns p->a; ensures result == 3; }
```

```expect
pass
```
