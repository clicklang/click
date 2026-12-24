# A write does not survive a call that folds its bytes

The callee consumes the written bytes directly and returns them inside a resource
that may hold them unwritten.

```c filename=t.c
void w(int *q); int f(int *q) { q[1] = 3; w(q); return q[1]; }
```

```click
verifying "t.c";
resource bufu(q: int32*) { owns uninitialized(q[0..4]); }
resource out(q: int32*) { owns bufu(q); }
resource cond(q: int32*, n: int32) { if n == 1 { owns uninitialized(q[0..4]); } }
resource inst(q: int32*) { field v: int32; owns uninitialized(q[0..4]); fact v == 1; }
extern void w(int32* q) { consumes q[1..2]; consumes uninitialized(q[0..1]); consumes uninitialized(q[2..4]); produces bufu(q); }
int32 f(int32* q) { consumes uninitialized(q[0..4]); produces bufu(q); ensures result == result; } by { step(); step(); unfold(bufu(q)); step(); fold(bufu(q)); close(); }
```

```expect
fail: read of uninitialized storage
```
