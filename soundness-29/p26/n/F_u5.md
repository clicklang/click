# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
struct t { int k; union { unsigned char c; int i; } u; };
int f(struct t *p) { struct t a; a.k = 1; a.u.c = 1; *p = a; return p->u.i; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
int32 f(struct t* p) { consumes uninitialized(*p);  ensures 0 == 0; }
```
```expect
pass
```
