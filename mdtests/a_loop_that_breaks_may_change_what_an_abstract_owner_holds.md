# A loop that breaks may change what an abstract owner holds

`use` may write the `*a` that `push` gave its owner, on either way out of the
loop.

```c filename=t.c
void push(int *c, int *a);
void use(int *c);
void pop(int *c, int *a);

int go(int *c, int *a, int n) {
    int i = 0;
    push(c, a);
    while (i < n) {
        use(c);
        if (i == 2) break;
        i = i + 1;
    }
    pop(c, a);
    return *a;
}
```

```click
verifying "t.c";

abstract resource box(c: int32*);

resource cell(a: int32*) {
    owns *a;
}

extern void push(int32* c, int32* a) {
    owns box(c);
    moves_in cell(a);
}

extern void use(int32* c) {
    owns box(c);
}

extern void pop(int32* c, int32* a) {
    owns box(c);
    moves_out cell(a);
}

int32 go(int32* c, int32* a, int32 n) {
    owns box(c);
    owns cell(a);
    ensures result == old(*a);
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i;
        owns box(c);
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == old(*a)` failed
```
