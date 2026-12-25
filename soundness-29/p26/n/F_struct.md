# x
```c filename=t.c
struct rc { char c; int x; };
void cp(struct rc *d);
void t8(unsigned char *q) { }
void f(struct rc *d) { cp(d); }
```
```click
verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
void t8(uint8* q) { owns q[0..8]; }
void f(struct rc* d) { owns *d;   }
```
```expect
pass
```
