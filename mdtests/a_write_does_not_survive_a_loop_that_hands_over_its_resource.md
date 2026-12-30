# A write does not survive a loop that hands over its resource

Each pass gives `out(q)` to `w`, so the head knows nothing about the bytes
written before the loop.

```c filename=t.c
void w(int *q); int f(int *q) { int i; i = 0; q[1] = 3; while (i < 3) { w(q); i = i + 1; } return q[1]; }
```

```click
verifying "t.c";
resource bufu(q: int32*) { owns uninitialized(q[0..4]); }
resource out(q: int32*) { owns bufu(q); }
extern void w(int32* q) { owns out(q); }
int32 f(int32* q) { owns out(q); ensures result == result; } by { step(); step(); unfold(out(q)); unfold(bufu(q)); step(); fold(bufu(q)); fold(out(q)); loop l { decreases 3 - to_integer(i); invariant 0 <= i and i <= 3; owns out(q); initialize by close(); maintain by { step(); step(); close(); } } unfold(out(q)); unfold(bufu(q)); step(); fold(bufu(q)); fold(out(q)); close(); }
```

```expect
fail: read of uninitialized storage
```
