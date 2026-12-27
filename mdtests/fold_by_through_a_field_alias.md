# Proving a fold through a field alias preserves access to the local

The explicit rewrite proves the fact required by `cell`. Unfolding it
through the equal address must still let the caller read `x`.

```c filename=alias.c
struct holder {
    int *q;
};

int *id(int *p);

int run(struct holder *d) {
    int x = 2;
    d->q = id(&x);
    return x;
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "alias.c";

resource cell(q: int32*) {
    owns *q;
    fact 2 <= *q;
}

extern int32* id(int32* p) {
    ensures result == p;
}

int32 run(struct holder *d) {
    owns d->q;
    ensures 2 <= result;
} by {
    step();
    step();
    step();
    step();
    fold(cell(d->q)) by {
        rewrite(d->q, &x);
        close();
    }
    unfold(cell(&x));
    step();
    close();
}
```

```expect
pass
```
