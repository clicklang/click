# x
```c filename=t.c
struct rc { char c; int x; };
void cp(struct rc *d);
void t8(unsigned char *q) { }
void f(unsigned char *o) { cp((struct rc *)(void *)o); }
```
```click
verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
void t8(uint8* q) { owns q[0..8]; }
void f(uint8* o) { owns o[0..8]; requires aligned(o, 4);   }
```
```expect
pass
```
