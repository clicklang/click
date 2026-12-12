# A store through a borrowed pointer leaves the pointer itself intact

The contract transfers the pointee inside `cell` and lends the memory
that holds the pointer. Refolding uses the current read of the pointer,
so the store must preserve both its definedness and its value.

```c filename=bump.c
struct holder { int *q; };
void bump(struct holder *h) { *h->q = 1; }
void bump_indirect(int **h) { **h = 1; }
```

```click
verifying "bump.c";

resource cell(p: int*) { owns *p; }

void bump(struct holder* h) {
    views *h;
    owns cell(h->q);
} by {
    unfold(cell(h->q));
    step_until(function.exit);
    fold(cell(h->q));
    close();
}

void bump_indirect(int** h) {
    views *h;
    owns cell(*h);
} by {
    unfold(cell(*h));
    step_until(function.exit);
    fold(cell(*h));
    close();
}
```

```expect
pass
```
