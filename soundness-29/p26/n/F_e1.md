# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
struct b { unsigned char *d; int n; };
void g(struct b *b) { b->n = 4; }
int f(struct b *b) { un(b->d + 1); g(b); return 0; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
void g(struct b* b) { owns *b; owns b->d[0..b->n]; requires b->n == 4; }
int32 f(struct b* b) { owns *b; owns b->d[0..b->n]; requires b->n == 4;  ensures 0 == 0; }
```
```expect
pass
```
