# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
struct s { int x; int y; };
int f(int c) { struct s a[2]; a[0].x = 1; a[0].y = 1; a[1].x = 2; a[0] = a[1]; return a[0].y; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
int32 f(int32 c) {  ensures 0 == 0; }
```
```expect
pass
```
