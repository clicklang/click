# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
int f(unsigned char *p) { int i = 0; while (i < 2) { int j = 0; while (j < 2) { un(p + j); j = j + 1; } p[0] = 1; i = i + 1; } return 0; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
int32 f(uint8* p) { owns p[0..4];  ensures 0 == 0; } by { step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns p[0..4];  } step_until(function.exit); close(); }
```
```expect
pass
```
