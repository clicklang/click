# A view may start at a negative literal index

A `views` clause whose literal start is negative names elements before the
base. The start is read as signed: it is not a range ending before its start.

```c filename=a_view_may_start_at_a_negative_literal_index.c
int32 probe(int32 a[]) {
    return 0;
}
```

```click checked-only
verifying "a_view_may_start_at_a_negative_literal_index.c";

int32 probe(int32 a[]) {
    views a[-1..1];
    ensures result == 0;
} by {
    step();
    close();
}
```

```expect
fail: x
```
