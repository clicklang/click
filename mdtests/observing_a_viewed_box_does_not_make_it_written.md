# Observing a viewed box does not make it written

The guard is settled by the C `if`, and `observe` gives out a view of bytes the
body does not call written.

```c filename=t.c
int g(int *q) { if (!q) return 0; int r = *q; return r; }
```

```click
verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
int32 g(int32* q) { views box(q); ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else { observe(box(q)); step_until(function.exit);  close(); } }
```

```expect
fail: read of uninitialized storage
```
