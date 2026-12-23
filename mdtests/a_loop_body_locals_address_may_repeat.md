# A loop-body local's address may repeat

Each turn of the loop has its own `cell`, and GCC and Clang place them all at
one address. The first turn's address is a number that outlives its object, so
the function can return 1. Previously the two objects' identities decided the
comparison `0`.

```c filename=a_loop_body_locals_address_may_repeat.c
int repeats(void) {
    unsigned long before = 0ul;
    int same = 0;
    for (int turn = 0; turn < 2; turn++) {
        int cell[1];
        cell[0] = 1;
        if (turn == 0) before = (unsigned long)cell;
        else same = before == (unsigned long)cell;
    }
    return same;
}
```

```click
verifying "a_loop_body_locals_address_may_repeat.c";

int32 repeats() {
    ensures result == 0;
}
```

```expect
fail: `ensures result == 0` failed for
```
