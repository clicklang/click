# A byte the caller kept survives a lent call before its locals end

The caller lends `p[mid..len]` to the second call and keeps `p[0..mid]`, so
`p[0]` keeps the value the first call wrote. At the function's exit the
locals' lifetimes have ended after the call, which changes the exit memory
without writing `p[0]`. The implicit closer starts its footprint
preservation at the region the read is named at, the second call, rather
than at the exit memory. The call's written range has the dead local `rest`
as its length, so its base is spelled at that call's exit:
`separate(memory(at(region(3).exit, ((p + mid) as (uint8 *)))[0u64..at(region(1).exit, rest)]), memory(p[0]))`.
`lend_halves_through_locals` names both halves with pointer locals.

`a_byte_the_lent_call_wrote_is_not_kept_before_its_locals_end.md` is the
refused counterpart.

```c filename=probe.c
void set_first(uint8* p, uint64 len, uint8 value) { p[0] = value; }
void lend_halves(uint8* p, uint64 len, uint64 mid) {
    uint64 rest = len - mid;
    set_first(p, mid, 3);
    set_first(p + mid, rest, 4);
}
void lend_halves_through_locals(uint8* p, uint64 len, uint64 mid) {
    uint8* left = p;
    uint8* right = p + mid;
    set_first(left, mid, 3);
    set_first(right, len - mid, 4);
}
```

```click
verifying "probe.c";

void set_first(uint8* p, uint64 len, uint8 value) {
    requires 0u64 < len;
    owns p[0..len];
    ensures p[0] == value;
}

void lend_halves(uint8* p, uint64 len, uint64 mid) {
    requires 0u64 < mid;
    requires mid < len;
    owns p[0..len];
    ensures p[0] == 3;
    ensures p[mid] == 4;
}

void lend_halves_through_locals(uint8* p, uint64 len, uint64 mid) {
    requires 0u64 < mid;
    requires mid < len;
    owns p[0..len];
    ensures p[0] == 3;
    ensures p[mid] == 4;
}
```

```expect
pass
```
