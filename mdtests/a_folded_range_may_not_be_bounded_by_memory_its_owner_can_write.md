# A folded range may not be bounded by memory its owner can write

`buf` owns as many cells of `p` as `*q` says, and only views `*q`. `f` owns
`*q` itself, so it could fold with `*q == 1`, store 5, and unfold ownership of
five cells where it was given one. The store to `p[4]` is out of bounds.

```c filename=a_folded_range_may_not_be_bounded_by_memory_its_owner_can_write.c
int f(int *p, int *q) {
    *q = 1;
    *q = 5;
    p[4] = 1;
    return 0;
}
```

```click
resource buf(p: int32*, q: int32*) {
    views *q;
    owns p[0..*q];
}

verifying "a_folded_range_may_not_be_bounded_by_memory_its_owner_can_write.c";

int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes *q;
} by {
    step();
    fold(buf(p, q));
    step();
    unfold(buf(p, q));
    step_until(function.exit);
    close();
}
```

```expect
fail: body views memory
```
