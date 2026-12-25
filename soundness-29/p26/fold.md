# x
```c filename=t.c
struct rc { char c; int x; };
void cp(struct rc *d);
void f(unsigned char *o, struct rc *d) { cp(d); }
```
```click
verifying "t.c";
resource By(q: uint8*) { owns q[0..8]; }
extern void cp(struct rc* d) { owns *d; }
void f(uint8* o, struct rc* d) { consumes o[0..8]; produces By(o); requires o == (d as (uint8*)); requires aligned(d, 4); } by { step(); fold(By(o)); step_until(function.exit); close(); }
```
```expect
pass
```
