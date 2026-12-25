# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
int f(unsigned char *p, int n) { int i = 0; un(p); while (i < n) { tc(p + 1); i = i + 1; } return p[0]; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
int32 f(uint8* p, int32 n) { consumes p[0..n]; requires 2 <= n; requires n <= 100;  ensures 0 == 0; } by { step_until(loop(0).entry); loop { decreases n - i; invariant 0 <= i and i <= n; owns p[1..2];  maintain by { step_until(loop.back_edge); close(); } } step_until(function.exit); close(); }
```
```expect
pass
```
