# A write on one path does not survive a call on the resource

`*q` is written only where `k > 0`, and the paths rejoin before `trash` takes the
resource back. What it returns does not say that the byte is written.

```c filename=t.c
void trash(int *p, int k);
int g(int *q, int k) { int r; if (k > 0) { *q = 1; } trash(q, k); if (k > 0) { r = *q; return r; } return 0; }
```

```click
verifying "t.c";
resource v(p: int32*, k: int32) { if k > 0 { owns uninitialized(*p); } }
extern void trash(int32* p, int32 k) { owns v(p, k); ensures true; }
int32 g(int32* q, int32 k) { owns v(q, k); ensures result == result; } by { step(); branch { true => { unfold(v(q, k)); step(); fold(v(q, k)); } false => { } } step(); branch { true => { unfold(v(q, k)); step(); step(); fold(v(q, k)); close(); } false => { } } step(); close(); }
```

```expect
fail: read of uninitialized storage
```
