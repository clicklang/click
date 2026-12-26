```c filename=a.c
void pop(int *c, int *p); void push(int *c, int *p); void pmove(int *c, int *p, int *s) { pop(c, s); *s = 9; push(c, s); push(c, p); }
void pushO(int *d, int *c); void popO(int *d, int *c); void conv(int *c); void unconv(int *c); void bumpg(int *c); void pusha(int *c, int *p, int n); void popa(int *c, int *p, int n);
void bump2(int *c, int *d); void close_box(int *c); void open_box(int *c); void pushk(int *c, int *p); int *popany(int *c);
void push(int *c, int *p); void pop(int *c, int *p); void pushs(int *c, int *p); void pops(int *c, int *p);
void bump(int *c); void bumps(int *c); void bumpo(int *c); void both(int *c, int *d); void pushb(int *c, int *d, int *p); void look(int *c); void nop(int *q); void nothing(void);
void wrap(int *c) { bump(c); }
void drain(int *c, int *p) { pop(c, p); *p = 9; }
int go(int *c, int *d, int *q) { int x = 7; push(c, &x); pmove(c, q, &x); pop(c, q); pop(c, &x); return x; }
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
abstract resource bag(c: int32*);
resource arr(p: int32*, n: int32) { owns p[0..n]; }
resource blk(p: int32*) { owns allocation(p, 4); owns *p; }
resource both2(c: int32*, d: int32*) { owns box(c); owns sack(d); }
extern void pushO(int32* d, int32* c) { owns sack(d); moves_in box(c); }
extern void popO(int32* d, int32* c) { owns sack(d); moves_out box(c); }
extern void conv(int32* c) { consumes box(c); produces bag(c); }
extern void unconv(int32* c) { consumes bag(c); produces box(c); }
extern void bumpg(int32* c) { owns bag(c); }
extern void pusha(int32* c, int32* p, int32 n) { owns box(c); moves_in arr(p, n); }
extern void popa(int32* c, int32* p, int32 n) { owns box(c); moves_out arr(p, n); }
extern void bump2(int32* c, int32* d) { owns both2(c, d); }
extern void close_box(int32* c) { consumes box(c); }
extern void open_box(int32* c) { produces box(c); }
extern void pushk(int32* c, int32* p) { owns box(c); moves_in blk(p); }
extern int32* popany(int32* c) { owns box(c); moves_out blk(result); }
void pmove(int32* c, int32* p, int32* s) { owns box(c); moves_in cell(p); } by { step(); unfold(cell(s)); step(); fold(cell(s)); step(); step(); step_until(function.exit); close(); }
int32 go(int32* c, int32* d, int32* q) {
 owns box(c); owns sack(d); owns *q; 
 ensures result == 7;
} by { step(); step(); fold(cell(&x)); step(); fold(cell(q)); step(); step(); unfold(cell(q)); step(); unfold(cell(&x));  step_until(function.exit); close(); }
```

```expect
pass
```
