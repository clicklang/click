# A field of a folded result is read beside its unwritten part

`mk` returns `reg(o)` folded. Its body owns `*o` plainly, so `t->arena` and
`q->arena` are read without opening it, although the same body holds unwritten
bytes. Later calls also place `st(o->arena)` through that field.

```c filename=program.c
struct a { int *data; int n; };
struct r { struct a *arena; int start; int end; };
void mk(struct a *p, struct r *o);
void fr(struct r *o);
int f(struct a *p, struct r *q, struct r *t) { mk(p, q); mk(p, t); fr(t); fr(q); return 0; }
```
```click
verifying "program.c";
resource st(p: struct a*) { field n: int32; owns *p; fact p->n == n; }
resource reg(q: struct r*) { field s: int32; field e: int32; field d: int32*; owns *q; owns uninitialized(d[s..e]); fact q->start == s; fact q->end == e; }
extern void mk(struct a* p, struct r* o) { owns y: st(p); consumes uninitialized(*o); produces x: reg(o); ensures o->arena == p; }
extern void fr(struct r* o) { consumes x: reg(o); consumes y: st(o->arena); produces *o; produces z: st(o->arena); ensures o->arena == old(o->arena); }
int32 f(struct a *p, struct r* q, struct r *t) { consumes y: st(p); produces z: st(p); owns uninitialized(*q); owns uninitialized(*t); ensures result == 0; } by {
 let { x: x } = step(mk, { y: y });
 let { x: w } = step(mk, { y: y });
 have t->arena == p by { close(); }
 let { z: z } = step(fr, { x: w, y: y });
 have q->arena == p by { close(); }
 let { z: z } = step(fr, { x: x, y: z });
 step(); close(); }
```
```expect
pass
```
