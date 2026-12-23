# A stated 64-bit range supplies its element bound

A premise `viewable(memory(p[0u64..n]))` states a valid span as well as viewable
bytes, in either spelling. The proof has the element bound without restating
it, and a caller that views the range supplies it.

```c filename=stated_span.c
int inner(int *p, unsigned long n) { return 0; }
int outer(int *p, unsigned long n) { return inner(p, n); }
```

```click
import click::separation;
verifying "stated_span.c";

theorem nonempty_range_is_an_object(p: int32*, n: uint64) {
    requires viewable(memory(p[0u64..n]));
    requires 0u64 < n;
    ensures p != 0 by {
        apply(click::separation::viewable_offset_nonnull(p, 0u64, n, 0u64));
        close();
    }
}

int32 inner(int32* p, uint64 n) {
    requires viewable(memory(p[0u64..n]));
    ensures n <= 2305843009213693951u64;
}

int32 outer(int32* p, uint64 n) {
    views p[0u64..n];
    ensures n <= 2305843009213693951u64;
}
```

```expect
pass
```
