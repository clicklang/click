# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
struct s { int x; int y; };
int gt(struct s a) { return a.y; }
int f(int c) { struct s a; a.x = 1; return gt(a); }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
int32 gt(struct s a) { ensures 0 == 0; }
int32 f(int32 c) {  ensures 0 == 0; }
```
```expect
pass
```
