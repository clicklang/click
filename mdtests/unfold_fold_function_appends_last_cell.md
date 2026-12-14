# A prefix sum at function exit

The closer reveals the two calls and applies the nonempty range law.
Both the fold body and the last cell read the returned state.

```c filename=unfold_fold_function_appends_last_cell.c
int32 prefix_sum_equation(int32 a[], int32 n) {
    return 0;
}
```

```click
verifying "unfold_fold_function_appends_last_cell.c";

function icount(p: int32[], lo: int32, hi: int32) -> Integer {
    (lo..hi).fold(0, |acc, k| { acc + to_integer(p[k]) })
}

int32 prefix_sum_equation(int32 a[], int32 n) {
    requires 0 < n;
    requires to_integer(n - 1) < 2147483647;
    views a[0..n];
    ensures icount(a, 0, n) == icount(a, 0, n - 1) + to_integer(a[n - 1]) by {
        step_until(function.exit);
        have 0 <= to_integer(n - 1);
        close();
    }
}
```

```expect
pass
```
