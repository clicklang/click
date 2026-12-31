# A loop folds and lends a struct `memset` wrote

Each pass folds the struct, lends it and unfolds it again. The fields come back written,
which is all the loop's `owns *p` needs from a pass that may lose the padding.

```c filename=a_loop_folds_and_lends_a_struct_memset_wrote.c
void *memset(void *, int, unsigned long);
struct pair {
    char tag;
    int value;
};
void update(struct pair *p);
int f(struct pair *p, int n) {
    unsigned char *bytes = (unsigned char *)(void *)p;
    int i;
    memset(p, 0, sizeof(*p));
    i = 0;
    while (i < n) {
        update(p);
        i = i + 1;
    }
    return p->value;
}
```

```click
verifying "a_loop_folds_and_lends_a_struct_memset_wrote.c";

resource cell(p: struct pair*) {
    owns *p;
}

extern void update(struct pair* p) {
    owns cell(p);
}

int32 f(struct pair* p, int32 n) {
    consumes *p;
    requires 0 <= n;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases to_integer(n) - to_integer(i);
        invariant 0 <= i and i <= n;
        owns *p;
        initialize by close();
        maintain by {
            fold(cell(p));
            step();
            unfold(cell(p));
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
