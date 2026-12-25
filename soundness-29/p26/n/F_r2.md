# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
struct t { int n; int a[3]; };
int f(struct t *p) { int i = 1; p->n = 1; while (i < 3) { p->a[i] = 1; i = i + 1; } return p->a[0]; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
int32 f(struct t* p) { consumes uninitialized(*p);  ensures 0 == 0; } by { step_until(loop(0).entry); loop { decreases 3 - i; invariant 1 <= i and i <= 3;  } step_until(function.exit); close(); }
```
```expect
pass
```
