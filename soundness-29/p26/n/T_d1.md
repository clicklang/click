# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
int f(unsigned char *p, unsigned char *q) { int i = 0; int s = 0; while (i < 2) { unsigned char *t = p; s = *p; *q = 1; un(p); p = q; q = t; i = i + 1; } return s; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
int32 f(uint8* p, uint8* q) { consumes p[0..1]; consumes uninitialized(q[0..1]);  ensures 0 == 0; } by { step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns p[0..1]; owns uninitialized(q[0..1]);  } step_until(function.exit); close(); }
```
```expect
pass
```
