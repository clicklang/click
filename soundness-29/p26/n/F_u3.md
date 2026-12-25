# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
struct t { int k; union { unsigned char c; int i; } u; };
void g(struct t *p) { p->u.c = 1; }
int f(struct t *p) { g(p); return p->u.i; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
void g(struct t* p) { consumes uninitialized(*p); produces p->k; produces p->u; }
int32 f(struct t* p) { consumes *p;  ensures 0 == 0; }
```
```expect
pass
```
