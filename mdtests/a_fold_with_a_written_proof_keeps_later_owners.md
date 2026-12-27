# A fold with a written proof keeps later owners

`q` and `p` are one address, so the cell that `unfold(cell(q))` returns owns
`*p`. The written proof of the `fold` must not hide that owner from the read in
`return *p;`. Expansion writes a `fold` that has an obligation this way.

```c filename=fold.c
int read_cell(int *p, int *q) {
    return *p;
}
```

```click
verifying "fold.c";

resource cell(p: int32*) {
    owns *p;
    fact 2 <= *p;
}

int32 read_cell(int32 *p, int32 *q) {
    requires q == p;
    owns *p;
    requires 2 <= *p;
    ensures 2 <= result;
} by {
    fold(cell(q)) by {
        close();
    }
    unfold(cell(q));
    step();
    close();
}
```

```expect
pass
```
