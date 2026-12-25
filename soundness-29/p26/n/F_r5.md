# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
struct t { int n; int a[3]; };
void g(int *q) { }
void h(struct t *p) { }
int f(struct t *p) { g(p->a); h(p); return 0; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
void g(int32* q) { consumes q[1..2]; produces uninitialized(q[1..2]); }
void h(struct t* p) { owns *p; }
int32 f(struct t* p) { consumes *p;  ensures 0 == 0; }
```
```expect
pass
```
