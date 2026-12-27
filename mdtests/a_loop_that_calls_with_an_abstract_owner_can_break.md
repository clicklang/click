# A loop that calls with an abstract owner can break

Both exits hold `box(c)`. The `break` leaves with the call's own observation of
that owner, which says nothing the owner does not.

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
    return 0;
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
    ensures result == 0;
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
pass
```
