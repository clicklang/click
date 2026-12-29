# Observing an authorized member held at least once shows its body

Inside the C branch `count` is positive, so `count of member(p)` includes a
member, whose body C may read. Only the total needs `authority(member(p))`.
The refusal is
`observing_an_authorized_count_that_may_be_zero_shows_no_body_rejected.md`.

```c filename=t.c
int first(int *p, int count) {
    if (count > 0) return *p;
    return 0;
}
```

```click
verifying "t.c";
authorized resource member(p: int32*) {
    owns *p;
}
int32 first(int32* p, int32 count) {
    requires 0 <= count;
    owns count of member(p);
    ensures count > 0 implies result == *p;
} by {
    if (count > 0) {
        observe(count of member(p));
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
