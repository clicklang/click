# `defined(&q->c + i)` states the range of the index

The member's own bytes are known, so the claim is the range of `i` that keeps
the sum in the member or one past its end. The start of the member cancels,
whatever index selected it. The requirement tells the body that range, and a
call shows it.

```c filename=run.c
struct i2 { int a; int b; }; struct outer { int x; struct i2 m; int t[3]; };
struct i2 gs;
int plus(struct i2 *q, int i) { int *y = &q->a + i; return 0; }
int minus(struct i2 *q, int i) { return 0; }
int wide(struct i2 *q, unsigned long u) { return 0; }
int nested(struct outer *n, int i) { return 0; }
int element(struct i2 *p, int i, int k) { return 0; }
int array(struct outer *n, int i) { return 0; }
int both(struct outer *n, int i, int j) { return 0; }
int same(struct i2 *q, int *y, int i) { return 0; }
int load(int *y, int i) { gs.a = 5; gs.b = 6; return *y; }
int top(void) { return load(&gs.b, 0); }
int past(int i) { int *y = &gs.a + i; return 0; }
int call(void) { return past(1); }
```

```click
verifying "run.c";

int32 plus(struct i2* q, int32 i) {
    requires defined(&q->a + i);
    ensures 0 <= i and i <= 1;
}
int32 minus(struct i2* q, int32 i) {
    requires defined(&q->a - i);
    ensures -1 <= i and i <= 0;
}
int32 wide(struct i2* q, uint64 u) {
    requires defined(&q->a + u);
    ensures u <= 1;
}
int32 nested(struct outer* n, int32 i) {
    requires defined(&n->m.b + i);
    ensures 0 <= i and i <= 1;
}
int32 element(struct i2* p, int32 i, int32 k) {
    requires defined(&p[k].b + i);
    ensures 0 <= i and i <= 1;
}
int32 array(struct outer* n, int32 i) {
    requires defined(n->t + i);
    ensures 0 <= i and i <= 3;
}
int32 both(struct outer* n, int32 i, int32 j) {
    requires defined(n->t + i) and i == 1 and j == 1;
    ensures defined((n->t + i) + j);
}
int32 same(struct i2* q, int32* y, int32 i) {
    requires y + i == &q->b + i and i == 0;
    ensures y == &q->b;
}
int32 load(int32* y, int32 i) {
    owns gs;
    requires i == 0;
    requires y + i == &gs.b + i;
    ensures result == 6;
}
int32 top() { owns gs; ensures result == 6; }
int32 past(int32 i) { requires defined(&gs.a + i); ensures result == 0; }
int32 call() { ensures result == 0; }
```

```expect
pass
```
