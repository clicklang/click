# reveal reads an `old` array argument at entry

`reveal(f(old(a)))` states `f`'s body at the array as it was at entry, so
after a store to `a[0]` the body reads the entry element. An array
parameter is the array at the call's state, which a `let` binding its
pointer would not keep: the body would read the stored element, here and
inside a fold's body.

```c filename=reveal_reads_an_old_array_argument_at_entry.c
void mark(int32 a[], int32 n) {
    a[0] = 1;
}
```

```click
verifying "reveal_reads_an_old_array_argument_at_entry.c";

function first(p: int32[]) -> Integer {
    to_integer(p[0])
}

function icount(p: int32[], lo: int32, hi: int32) -> Integer {
    (lo..hi).fold(0, |acc, k| { acc + to_integer(p[k]) })
}

void mark(int32 a[], int32 n) {
    requires 0 < n;
    requires a[0] == 5;
    owns a[0..n];
} by {
    step();
    have first(old(a)) == 5 by {
        reveal(first(old(a)));
        close();
    }
    have first(a) == 1 by {
        reveal(first(a));
        close();
    }
    reveal(icount(old(a), 0, 1));
    step_until(function.exit);
}
```

```expect
pass
```
