# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
int f(unsigned char *p) { int i = 0; unsigned char a[2]; a[0] = 1; while (i < 2) { un(a); if (i < 1) { a[i] = 2; } i = i + 1; } return a[0]; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
int32 f(uint8* p) {  ensures 0 == 0; } by { step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns a[0..1];  } step_until(function.exit); close(); }
```
```expect
pass
```
