# A loop that writes a `_Bool` local through a stored pointer is refused

The loop head takes `o` to hold 0 or 1, since the body assigns it. The body
then writes 2 through the pointer `stash` stored, so the pass may not return to
that head.

```c filename=stored.c
struct holder {
    unsigned char *p;
};

void stash(struct holder *x, unsigned char *p) { x->p = p; }

int f(int n, struct holder *x) {
    _Bool o = 0;
    stash(x, (unsigned char *)&o);
    int i = 0;
    while (i < n) {
        o = 1;
        *(x->p) = 2;
        i = i + 1;
    }
    return o;
}
```

```click
verifying "stored.c";

void stash(struct holder* x, uint8* p) {
    owns x->p;
    ensures x->p == p;
}

int32 f(int32 n, struct holder* x) {
    owns x->p;
    ensures result <= 1;
} by {
    step_until(loop(0).entry);
    loop {
        decreases to_integer(n) - to_integer(i);
        invariant 0 <= i;
        invariant x->p == (&o as (uint8*));
        maintain by {
            step_until(loop(0).back_edge);
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: the loop body may leave the `_Bool` local `o` holding a byte other than 0 or 1
```
