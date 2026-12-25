# x
```c filename=t.c
struct rc { char c; int x; };
void cp(struct rc *d);
void un1(unsigned char *q);
void t8(unsigned char *q) { }
void f(unsigned char *o, struct rc *d) { cp(d); un1(o + 1); }
```
```click
verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
extern void un1(uint8* q) { consumes uninitialized(q[0..1]); }
void t8(uint8* q) { owns q[0..8]; }
void f(uint8* o, struct rc* d) { consumes o[0..8];  requires o == (d as (uint8*)); requires aligned(d, 4);  }
```
```expect
pass
```
