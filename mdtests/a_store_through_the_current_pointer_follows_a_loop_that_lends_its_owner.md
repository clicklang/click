# a store through the current pointer follows a loop that lends its owner

The loop may put another block in the box. The pointer the box holds after the
loop is usable, and a store through it leaves the box as it was.

```c filename=owner.c
struct n { int v; int w; };
struct o { struct n *p; };
void put(struct o *a, int c);
int f(struct o *a, int c) {
    int u = 0;
    int i = 0;
    while (i < c) {
        put(a, 7);
        i = i + 1;
    }
    a->p->v = 3;
    return 0;
}
```

```click
verifying "owner.c";

resource held(o: struct o*) {
    owns *o;
    let x: struct n* where o->p == x;
    owns *(x);
    owns allocation(x, 8);
    fact aligned(x, 4);
    fact x != 0;
}

extern void put(struct o* a, int32 c) { owns held(a); }

int32 f(struct o* a, int32 c) { owns held(a); }
by {
    step();
    step();
    step();
    step();
    loop {
        decreases c - i;
        owns held(a);
        maintain by {
            step();
            step();
            close();
        }
    }
    let { x: x2 } = unfold(held(a));
    have a->p == x2 by { close(); }
    step();
    have a->p == x2 by { close(); }
    fold(held(a));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
