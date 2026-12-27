# A C test does not make a guarded resource written

The guard of `box(q)` is unknown until the C `if` settles it. Its body still
does not say that `*q` is written.

```c filename=t.c
int g(int *q) { if (!q) return 0; int r = *q; return r; }
```

```click
verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
int32 g(int32* q) { owns box(q); ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else { unfold(box(q)); step_until(function.exit); fold(box(q)); close(); } }
```

```expect
fail: read of uninitialized storage
```
