# A fold takes no witness that a proof chose at a local the C never addresses

Unfolding `some` would name `&i` as a pointer the program computes, which is
kept apart from such a local. `q` stands for the same address.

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
fail: fold body requirement has no source spelling
```
