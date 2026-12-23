# A pointer to a type parameter that a value holds has no step

`t` has no `T*` parameter, but `b` holds one. Stepping it by 8 bytes in the one
proof of `t` would prove `ok` for a `Box<int32>`, and so 1 for `gap`, which
returns 0.

```c filename=gap.c
int gap(int *p) { return (unsigned long)(p + 1) == (unsigned long)p + 8; }
```

```click
verifying "gap.c";

spec enum Box<A> { Full(A*), Empty, }

function ok<A>(b: Box<A>) -> int32 {
    match b {
        Box::Full(p) => if address(p + 1) == address(p) + 8u64 { 1 } else { 0 },
        Box::Empty => 1,
    }
}

theorem t<T>(b: Box<T>) {
    ensures ok(b) == 1 by {
        match b {
            Box::Full(p) => { close(); }
            Box::Empty => { close(); }
        }
    }
}

int32 gap(int32* p) {
    views p[0..1];
    ensures result == 1;
} by {
    have address(p + 1) == address(p) + 8u64 by { apply(t(Box::Full(p))); close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `ok(b) == 1`
```
