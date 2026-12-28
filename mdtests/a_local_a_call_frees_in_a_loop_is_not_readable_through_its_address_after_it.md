# A local a call frees in a loop is not readable through its address after it

The last pass leaves `d` pointing into a freed block, and `*pp` reads it.

```c filename=t.c
int *get(void);
void drop(int *p);
void make(int **out);
void make_node(int **out);
void drop_node(int *p);
int f(void) {
    int i = 0;
    int *d = 0;
    int **pp = &d;
    int u = 0;
    while (i < 3) {
        d = get();
        drop(d);
        i = i + 1;
    }
    u = *pp == 0;
    return 0;
}
```

```click
verifying "t.c";

extern int32* get() {
    produces result[0..1];
    produces allocation(result, 4);
    ensures result != 0;
}
extern void drop(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires p != 0;
}
extern void make(int32** out) {
    owns out[0..1];
    ensures out[0] != 0;
    produces out[0][0..1];
    produces allocation(out[0], 4);
}
resource node(x: int32*) {
    owns x[0..1];
    owns allocation(x, 4);
}
extern void make_node(int32** out) {
    owns out[0..1];
    ensures out[0] != 0;
    produces node(out[0]);
}
extern void drop_node(int32* p) { consumes node(p); }

int32 f() {
    ensures true;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        initialize by close();
        maintain by {
            step();
            step();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
