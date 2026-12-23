# A fold does not join two ranges into one longer than a range may be

`join` puts `data[l..h]` and `data[t..cap]` together, as in
[`fold_joins_ranges_abutting_by_proved_equality.md`](fold_joins_ranges_abutting_by_proved_equality.md),
but states no bound on `cap`. `h` calls it with `[0..1000000000)` and
`[1000000000..2000000000)`. Each piece fits an `int32` range, which holds at
most 1,073,741,823 `int32` cells, and their join does not. `len` reads that
limit from the `suffix` it owns, so accepting `join` proved that `h` returns
1. The compiled `h` returns 2.

```c filename=join.c
void join(int *data, int cap) {
}
int len(int *data, int start, int cap) { return cap - start <= 1073741823 ? 1 : 2; }
int h(int *data) { join(data, 2000000000); return len(data, 0, 2000000000); }
```

```click
resource suffix(data: int32*, cap: int32) {
    field start: int32;
    owns data[start..cap];
    fact 0 <= start;
    fact start <= cap;
}

resource piece(data: int32*) {
    field lo: int32;
    field hi: int32;
    owns data[lo..hi];
    fact 0 <= lo;
    fact lo < hi;
}

verifying "join.c";

void join(int32* data, int32 cap) {
    consumes a: piece(data);
    consumes b: suffix(data, cap);
    requires a.hi == b.start;
    produces c: suffix(data, cap);
    ensures c.start == old(a.lo);
} by {
    let { lo: l, hi: h } = unfold(a);
    let { start: t } = unfold(b);
    have h == t by {
        close();
    }
    have h <= cap by {
        deduce(
            h == t,
            t <= cap
        );
    }
    have l < cap;
    have l <= cap;
    let c = fold(suffix(data, cap), { start: l });
}

int32 len(int32* data, int32 start, int32 cap) {
    owns s: suffix(data, cap);
    requires s.start == start;
    ensures result == 1;
} by {
    let { start: q } = unfold(s);
    have q == start;
    have 0 <= start;
    have cap - start <= 1073741823;
    step();
    let s = fold(suffix(data, cap), { start: q });
    close();
}

int32 h(int32* data) {
    consumes a: piece(data);
    consumes b: suffix(data, 2000000000);
    requires a.lo == 0;
    requires a.hi == 1000000000;
    requires b.start == 1000000000;
    produces c: suffix(data, 2000000000);
    ensures result == 1;
}
```

```expect
fail: fold requires ownership of the complete instance body
```
