# A pointer read before a call that kept its box with a field is not usable after the free

`end` frees the block in the box `b`. Neither the store nor `tick` changed `b->p`,
which `st(b)` owned across both.

```c filename=t.c
struct box { int *p; };
void tick(void);
void end(struct box *b);
int f(struct box *b, struct box *o, int *e) {
    int *x = b->p;
    e[0] = 1; tick(); end(b);
    return x == 0;
}
```

```click
verifying "t.c";
abstract resource token();
resource st(b: struct box*) { field q: int32; owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }
extern void tick() { owns token(); }
extern void end(struct box* b) { consumes h: st(b); }
int32 f(struct box* b, struct box* o, int32* e) { owns token(); owns e[0..1]; consumes g: st(b); owns k: st(o); ensures 0 == 0; } by { let { q: q0 } = unfold(g); step(); step(); let g = fold(st(b), { q: 0 }); step(); step(); step(end, { h: g }); step_until(function.exit); close(); }
```

```expect
fail: use of a pointer into a freed allocation
```
