# A loop exit records the order of two pointers in one allocation

The cursor and endpoint are separate parameters. Recording the false guard
at the abstract exit must preserve both positions, including a one-past end.

```c filename=order.c
int before(unsigned char *p, unsigned char *end) {
    while (p < end) { p = end; }
    return 0;
}
```

```click
verifying "order.c";
int32 before(uint8* p, uint8* end) {
    requires same_allocation(p, end);
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases to_integer(end - p);
        invariant same_allocation(p, end);
        maintain by { step(); }
    }
    step_until(function.exit);
}
```

```expect
pass
```
