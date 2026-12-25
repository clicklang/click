# A folded guarded box cannot lend unwritten bytes

The call reads `*p` out of `box(q)` without an `unfold`.

```c filename=t.c
int h(int *p) { return *p; }
int g(int *q) { if (!q) return 1; return h(q); }
```

```click
verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
int32 h(int32* p) { views *p; ensures result == old(*p); }
int32 g(int32* q) { owns box(q); ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else {  step_until(function.exit);  close(); } }
```

```expect
fail: holds its range as initialized
```
