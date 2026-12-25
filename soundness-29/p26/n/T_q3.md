# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
void gg(unsigned char *p, int *g) { un(p); *g = 0; }
int f(unsigned char *p, int *g) { gg(p, g); wr(p); return 0; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
void gg(uint8* p, int32* g) { owns *g; requires *g == 1; consumes p[0..1]; if *g == 1 { produces p[0..1]; } if *g != 1 { produces uninitialized(p[0..1]); } ensures *g == 0; }
int32 f(uint8* p, int32* g) { owns *g; requires *g == 1; owns p[0..1];  ensures 0 == 0; }
```
```expect
pass
```
