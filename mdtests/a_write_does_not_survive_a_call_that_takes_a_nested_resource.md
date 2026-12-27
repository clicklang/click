# A write does not survive a call that takes a nested resource

The unwritten bytes are two folds deep in what the call takes.

```c filename=t.c
void w(int *q); int f(int *q) { q[1] = 3; w(q); return q[1]; }
```

```click
verifying "t.c";
resource bufu(q: int32*) { owns uninitialized(q[0..4]); }
resource out(q: int32*) { owns bufu(q); }
resource cond(q: int32*, n: int32) { if n == 1 { owns uninitialized(q[0..4]); } }
resource inst(q: int32*) { field v: int32; owns uninitialized(q[0..4]); fact v == 1; }
extern void w(int32* q) { owns out(q); }
int32 f(int32* q) { owns out(q); ensures result == result; } by { unfold(out(q)); unfold(bufu(q)); step(); fold(bufu(q)); fold(out(q)); step(); unfold(out(q)); unfold(bufu(q)); step(); fold(bufu(q)); fold(out(q)); close(); }
```

```expect
fail: read of uninitialized storage
```
