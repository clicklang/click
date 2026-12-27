# A fold can hide the address of a local the C never takes

Unfolding `some` names the pointer it hid as an unknown one. That pointer is
`&i` here, so `i` is not known to be apart from it, and the store to `i` has
no ownership left to use.

```c filename=f.c
int f(void) {
    int i;
    i = 1;
    i = 2;
    return i;
}
```

```click
verifying "f.c";

resource cell(p: int32*) { owns p[0..1]; }

resource some() {
    let p: int32* where p != 0;
    owns cell(p);
}

int32 f() {
    ensures result == 7;
} by {
    step();
    step();
    have exists (p: int32*) { p == &i } by {
        witness(&i);
        close();
    }
    let q = obtain(exists (p: int32*) { p == &i });
    have q == &i by { close(); }
    fold(cell(q));
    fold(some());
    unfold(some());
    step();
    step();
    close();
}
```

```expect
fail: missing resource fact `owns i[0..1]`
```
