# A local an abstract owner returns unwritten is not written after a loop

The function wrote `x` before the box took it, which says nothing about the
bytes the box hands back.

```c filename=t.c
void give(int *c, int *a);
void use(int *c);
void take(int *c, int *a);

int f(int *c, int n) {
    int x = 7;
    int i = 0;
    give(c, &x);
    while (i < n) {
        use(c);
        i = i + 1;
    }
    take(c, &x);
    return x;
}
```

```click
verifying "t.c";

resource cell(p: int32*) {
    owns *p;
}

resource raw(p: int32*) {
    owns uninitialized(*p);
}

abstract resource box(c: int32*);

extern void give(int32* c, int32* a) {
    owns box(c);
    moves_in cell(a);
}

extern void use(int32* c) {
    owns box(c);
}

extern void take(int32* c, int32* a) {
    owns box(c);
    produces raw(a);
}

int32 f(int32* c, int32 n) {
    owns box(c);
    ensures result == result;
} by {
    step_until(call(give, 0).entry);
    fold(cell(&x));
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i;
        owns box(c);
    }
    step();
    unfold(raw(&x));
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
