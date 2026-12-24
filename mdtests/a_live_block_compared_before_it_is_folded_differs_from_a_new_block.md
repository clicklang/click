# A live block compared before it is folded differs from a new block

The comparison looks for ownership that is open where it runs, so a proof folds
`p` into `cell` after comparing it.

```c filename=a_live_block_compared_before_it_is_folded_differs_from_a_new_block.c
int *make(int n);
void drop(int *p);

int two(void) {
    int *p = make(1);
    int *q = make(2);
    int r = p == q;
    drop(p);
    drop(q);
    return r;
}
```

```click
verifying "a_live_block_compared_before_it_is_folded_differs_from_a_new_block.c";

resource cell(p: int32*) {
    owns allocation(p, 4);
    owns p[0..1];
}

extern int32* make(int32 n) {
    allocates(result, 4);
    produces result[0..1];
    ensures result != 0;
    ensures *result == n;
}

extern void drop(int32* p) {
    consumes allocation(p, 4);
    consumes p[0..1];
}

int32 two() {
    ensures result == 0;
} by {
    step();
    step();
    step();
    step();
    fold(cell(p));
    unfold(cell(p));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
