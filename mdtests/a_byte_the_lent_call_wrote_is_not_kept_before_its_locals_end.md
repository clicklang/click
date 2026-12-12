# A byte the lent call wrote is not kept before its locals end

The counterpart of
`a_byte_the_caller_kept_survives_a_lent_call_before_its_locals_end.md`: the
second call is lent `p[0..mid]` again, which holds `p[0]`, so the first
call's value is not preserved past it, even with the bytes after `mid` lent
last, and the claim is refused.

```c filename=probe.c
void set_first(uint8* p, uint64 len, uint8 value) { p[0] = value; }
void lend_overlapping(uint8* p, uint64 len, uint64 mid) {
    uint64 rest = len - mid;
    set_first(p, mid, 3);
    set_first(p, mid, 4);
    set_first(p + mid, rest, 5);
}
```

```click
verifying "probe.c";

void set_first(uint8* p, uint64 len, uint8 value) {
    requires 0u64 < len;
    owns p[0..len];
    ensures p[0] == value;
}

void lend_overlapping(uint8* p, uint64 len, uint64 mid) {
    requires 0u64 < mid;
    requires mid < len;
    owns p[0..len];
    ensures p[0] == 3;
}
```

```expect
fail: `ensures p[0] == 3` failed for `13:5 (in lend_overlapping)`
```
