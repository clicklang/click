# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
int f(unsigned char *p) { tc(p + 2); tc(p); tc(p + 1); tc(p + 3); return 0; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
int32 f(uint8* p) { owns p[0..4];  ensures 0 == 0; }
```
```expect
pass
```
