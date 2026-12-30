# a variable index that may be between two pieces is refused

`a[4]` is in neither piece, and the facts allow `i == 4`.

```c filename=a_variable_index_that_may_be_between_two_pieces_is_refused.c
int stored(int *a, int i) {
    a[i] = 3;
    return 0;
}
```

```click
verifying "a_variable_index_that_may_be_between_two_pieces_is_refused.c";

int32 stored(int32* a, int32 i) {
    requires 1 <= i and i <= 4;
    owns a[0..4];
    owns a[5..6];
}
```

```expect
fail: missing resource fact `owns a[i]`
```
