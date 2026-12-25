# x
```c filename=t.c
void un(unsigned char *q) { }
void wr(unsigned char *q) { *q = 1; }
void tc(unsigned char *q) { }
struct t { unsigned int a : 3; unsigned int b : 5; unsigned int c : 24; };
int f(struct t *p) { p->a = 1; return 0; }
```
```click
verifying "t.c";
void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void tc(uint8* q) { owns q[0..1]; }
int32 f(struct t* p) { consumes uninitialized(*p); produces *p;  ensures 0 == 0; }
```
```expect
pass
```
