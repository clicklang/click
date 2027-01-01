# Blocks whose size is required to be positive have different addresses

`make` cannot be called with `n == 0`, so each block it returns holds a byte.

```c filename=blocks_of_a_size_required_positive_have_different_addresses.c
void free(void *p);
uint8 *make(int32 n);

int32 f(int32 n) {
    uint8 *p = make(n);
    uint8 *q = make(n);
    int32 different = p != q;
    free(q);
    free(p);
    return different;
}
```

```click
verifying "blocks_of_a_size_required_positive_have_different_addresses.c";

extern uint8 *make(int32 n) {
    requires 0 < n;
    ensures result != 0;
    allocates(result, n);
    produces uninitialized(result[0..n]);
}

int32 f(int32 n) {
    requires 0 < n;
    ensures result == 1;
} by {
    step_until(statement(2).entry);
    have 1 <= n by { close(); }
    have viewable(p[0..n]) by { close(); }
    have contains(memory(p[0..n]), memory(p[0..1])) by { apply(click::separation::contains_subrange(p, 0, n, 0, 1)); close(); }
    have viewable(p[0..1]) by { apply(click::separation::viewable_restrict(memory(p[0..n]), memory(p[0..1]))); close(); }
    have viewable(q[0..n]) by { close(); }
    have contains(memory(q[0..n]), memory(q[0..1])) by { apply(click::separation::contains_subrange(q, 0, n, 0, 1)); close(); }
    have viewable(q[0..1]) by { apply(click::separation::viewable_restrict(memory(q[0..n]), memory(q[0..1]))); close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
