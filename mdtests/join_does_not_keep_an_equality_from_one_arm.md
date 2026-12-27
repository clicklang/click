# a join does not keep an equality that only one arm knows

The twin of
[`proof_if_join_keeps_memory_owned_under_an_equal_name.md`](proof_if_join_keeps_memory_owned_under_an_equal_name.md)
without `requires p == q`. The first arm knows `p == q`; the second does not.
The joined proof must not write `*p` as the owned `*q`.

```c filename=join_does_not_keep_an_equality_from_one_arm.c
void f(int *p, int *q, int *o, int n) {
    *p = 1;
}
```

```click
verifying "join_does_not_keep_an_equality_from_one_arm.c";

resource cell(o: int32*) { owns *o; }

void f(int32* p, int32* q, int32* o, int32 n) {
    owns *q;
    owns cell(o);
    ensures *p == 1;
} by {
    if p == q {
        unfold(cell(o));
        fold(cell(o));
    } else {
        unfold(cell(o));
        fold(cell(o));
    }
    step();
    step();
    close();
}
```

```expect
fail: missing resource fact
```
