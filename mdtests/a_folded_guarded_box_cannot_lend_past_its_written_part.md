# A folded guarded box cannot lend past its written part

The call asks for the unwritten element beside the written one.

```c filename=t.c
int h(int *p) { return p[0]; }
int g(int *q) { if (!q) return 1; return h(q); }
```

```click
verifying "t.c";
resource a(p: int32*) { if p != 0 { owns p[0..1]; owns uninitialized(p[1..2]); } }
int32 h(int32* p) { views p[0..2]; ensures result == old(p[0]); }
int32 g(int32* q) { owns a(q); ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else {  step_until(function.exit);  close(); } }
```

```expect
fail: holds its range as initialized
```
