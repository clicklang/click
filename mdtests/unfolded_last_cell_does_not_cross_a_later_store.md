# The last cell belongs to the state in which it was read

The first equation reads the cell after the first store. A second store
to the same cell changes the sum.

```c filename=unfolded_last_cell_does_not_cross_a_later_store.c
void mark_twice(int32 a[], int32 n, int32 i) {
    a[i] = 1;
    a[i] = 2;
}
```

```click
verifying "unfolded_last_cell_does_not_cross_a_later_store.c";

function icount(p: int32[], lo: int32, hi: int32) -> Integer {
    (lo..hi).fold(0, |acc, k| { acc + to_integer(p[k]) })
}

void mark_twice(int32 a[], int32 n, int32 i) {
    requires 0 <= i;
    requires i < n;
    requires n <= 1073741823;
    owns a[0..n];
} by {
    step();
    have 0 <= i;
    have i < 2147483647 by {
        deduce(i < n, n <= 1073741823);
    }
    have icount(a, 0, i + 1) == icount(a, 0, i) + 1 by {
        reveal(icount(a, 0, i + 1));
        reveal(icount(a, 0, i));
        apply(click::fold::int32_append(0, i, 0, |acc: Integer, k: int32| -> Integer { acc + to_integer(a[k]) }));
        close();
    }
    step();
    have icount(a, 0, i + 1) == icount(a, 0, i) + 1;
}
```

```expect
fail: tactic 5: `have` failed for `icount(a, 0, (i + 1)) == (icount(a, 0, i) + 1)`
```
