# A hidden block may be returned after another was freed

`eat` frees the block that one `b(0)` hides, and `hideb` returns a `b(0)` that
hides another. Both blocks are written `q`, the name `b` gives them, but nothing
says that they are the same block.

```c filename=t.c
struct w;
void eat(void);
void hideb(int *x);
int *takex(struct w *u);
void f(struct w *u) {
    int *x0 = takex(u);
    eat();
    hideb(x0);
}
```

```click
verifying "t.c";

abstract resource own(u: struct w*);
resource b(k: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}
resource blk(x: int32*) {
    owns *x;
    owns allocation(x, 4);
}

extern void eat() { consumes b(0); }
extern void hideb(int32* x) { consumes blk(x); produces b(0); }
extern int32* takex(struct w* u) { owns own(u); moves_out blk(result); }

void f(struct w* u) {
    owns own(u);
    owns 1 of b(0);
    ensures 0 == 0;
} by {
    step_until(statement(1).entry);
    step_until(statement(2).entry);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
