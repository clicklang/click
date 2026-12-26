```c filename=a.c
void push(int *c, int *p); void pop(int *c, int *p); void pushs(int *c, int *p); void pops(int *c, int *p);
void bump(int *c); void bumps(int *c); void bumpo(int *c); void both(int *c, int *d); void pushb(int *c, int *d, int *p); void look(int *c); void nop(int *q); void nothing(void);
void wrap(int *c) { bump(c); }
void drain(int *c, int *p) { pop(c, p); *p = 9; }
int go(int *c, int *d, int *q, int *a, int n, int i) { bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); bump(c); return a[i]; }
```

```click
import click::separation;
verifying "a.c";
abstract resource box(c: int32*);
abstract resource sack(c: int32*);
resource cell(p: int32*) { owns *p; }
resource outer(c: int32*) { owns box(c); }
extern void push(int32* c, int32* p) { owns box(c); moves_in cell(p); }
extern void pop(int32* c, int32* p) { owns box(c); moves_out cell(p); }
extern void pushs(int32* c, int32* p) { owns sack(c); moves_in cell(p); }
extern void pops(int32* c, int32* p) { owns sack(c); moves_out cell(p); }
extern void bump(int32* c) { owns box(c); }
extern void bumps(int32* c) { owns sack(c); }
extern void bumpo(int32* c) { owns outer(c); }
extern void both(int32* c, int32* d) { owns box(c); owns sack(d); }
extern void pushb(int32* c, int32* d, int32* p) { owns box(c); owns sack(d); moves_in cell(p); }
extern void look(int32* c) { views box(c); }
extern void nop(int32* q) { owns *q; }
extern void nothing() { ensures true; }
void wrap(int32* c) { owns box(c); } by { step(); step_until(function.exit); close(); }
void drain(int32* c, int32* p) { owns box(c); produces cell(p); } by { step(); unfold(cell(p)); step(); fold(cell(p)); step_until(function.exit); close(); }
int32 go(int32* c, int32* d, int32* q, int32* a, int32 n, int32 i) {
 owns box(c); owns sack(d); owns *q; owns a[0..n]; requires 0 <= i and i < n; 
 ensures result == old(a[i]);
} by {  step_until(function.exit); close(); }
```

```expect
pass
```
