# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
struct b { unsigned char *d; int n; int cap; };
int f(struct b *b) { int i = 0; while (i < 2) { b->d[b->n] = 1; b->n = b->n + 1; i = i + 1; } return 0; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
resource Cell(p: uint8*) { owns p[0..1]; }
resource Raw(p: uint8*) { owns uninitialized(p[0..1]); }
resource On(p: uint8*, k: int32) { if k == 1 { owns p[0..1]; } }
resource Off(p: uint8*, k: int32) { if k != 1 { owns uninitialized(p[0..1]); } }
resource Two(p: uint8*) { owns Cell(p); owns Cell(p + 1); }
resource Buf(b: struct b*) { owns *b; owns b->d[0..b->n]; owns uninitialized(b->d[b->n..b->cap]); fact 0 <= b->n; fact b->n <= b->cap; fact b->cap <= 100; }
int32 f(struct b* b) { owns Buf(b); requires b->n == 0; requires b->cap == 4;  ensures 0 == 0; } by { step_until(loop(0).entry);  loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns Buf(b); invariant b->n == i;  maintain by { unfold(Buf(b)); step(); step(); step(); fold(Buf(b)); close(); } }  step_until(function.exit);  close(); }
```
```expect
pass
```
