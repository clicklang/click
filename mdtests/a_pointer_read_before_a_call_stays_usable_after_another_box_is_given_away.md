# A pointer read before a call stays usable after another box is given away

`end` takes the other box, and the block in `held(b)` is a different one.

```c filename=t.c
struct box { int *p; };
void tick(void);
void end(struct box *b);
int f(struct box *b, struct box *other) {
    int *old = b->p;
    tick();
    end(other);
    return old == 0;
}
```

```click
verifying "t.c";
resource block(p: int32*) { if p != 0 { owns p[0..1]; owns allocation(p, 4); } }
resource held(b: struct box*) { owns b->p; owns block(b->p); }
abstract resource token();
extern void tick() { owns token(); }
extern void end(struct box* b) { consumes held(b); }
int32 f(struct box* b, struct box* other) {
    owns token();
    consumes held(other);
    owns held(b);
    ensures 0 == 0;
} by {
    unfold(held(b));
    step();
    step();
    fold(held(b));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
