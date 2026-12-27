# A loop does not restate a separation after moving the buffer

The body gives `n` the buffer `*b` points to, which may be where `z` points. The
fold says nothing about the old buffer holding the new one, so `close()` does not
take the old separation for the restated invariant.

```c filename=a_loop_does_not_restate_a_separation_after_moving_the_buffer.c
struct vec { int *data; int len; };
void take(struct vec *n, int **b, int *z) {
    int i = 0;
    while (i < 1) {
        int *t = n->data;
        n->data = *b;
        *b = t;
        i = i + 1;
    }
}
```

```click
verifying "a_loop_does_not_restate_a_separation_after_moving_the_buffer.c";
resource vec(p: struct vec*) {
    field len: int32;
    owns *p;
    owns p->data[0..1];
    fact p->len == len;
}
resource spare(b: int32**) {
    owns *b;
    owns (*b)[0..1];
}
void take(struct vec* n, int32** b, int32* z) {
    owns l: vec(n);
    owns spare(b);
    requires separate(l, memory(*z));
    ensures separate(l, memory(*z));
} by {
    step_until(loop(0).entry);
    loop {
        owns l;
        owns spare(b);
        invariant 0 <= i;
        invariant i <= 1;
        invariant separate(l, memory(*z));
        decreases 1 - i;
        maintain by {
            unfold(l);
            unfold(spare(b));
            step();
            step();
            step();
            step();
            fold(l);
            fold(spare(b));
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: remained open
```
