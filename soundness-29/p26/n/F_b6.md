# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
void ur(unsigned char *q, int a, int b) { }
int f(unsigned char *p, int i, int j, int n) { ur(p, 0, 1); ur(p, 2, 3); wr(p); return 0; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
void ur(uint8* q, int32 a, int32 b) { consumes q[a..b]; produces uninitialized(q[a..b]); }
int32 f(uint8* p, int32 i, int32 j, int32 n) { requires 0 <= i and i < n; requires 0 <= j and j < n; requires n <= 100; owns p[0..n]; requires n == 4;  ensures 0 == 0; }
```
```expect
pass
```
