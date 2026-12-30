# A loop may drop the block of a pointer and make another

Each pass reads `c`, frees its block and puts a new one in its place. The loop holds
the block that `c` names, so nothing needs to be said of the ones before it.

```c filename=t.c
int *make(int n);
void drop(int *c);

int f(int *p, int n) {
    int *c = p;
    int u = 0;
    int i = 0;
    while (i < n) {
        u = c == 0;
        drop(c);
        c = make(i);
        i = i + 1;
    }
    u = c == 0;
    drop(c);
    return u;
}
```

```click
verifying "t.c";

resource block(q: int32*) {
    field value: int32;
    owns *q;
    owns allocation(q, 4);
    fact q != 0;
    fact *q == value;
}

extern int32* make(int32 n) {
    produces made: block(result);
}

extern void drop(int32* c) {
    consumes held: block(c);
}

int32 f(int32* p, int32 n) {
    consumes held: block(p);
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        owns held: block(c);
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
