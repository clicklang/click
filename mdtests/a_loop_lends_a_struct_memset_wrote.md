# A loop lends a struct `memset` wrote

`update` may leave the padding `memset` wrote unwritten. The loop head stands for every
pass, so it takes the padding as unwritten and the fields as written.

```c filename=a_loop_lends_a_struct_memset_wrote.c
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
verifying "a_loop_lends_a_struct_memset_wrote.c";

extern void update(struct pair* p) {
    owns *p;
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
            step();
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
