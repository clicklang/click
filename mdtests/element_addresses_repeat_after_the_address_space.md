# Element addresses repeat after the address space

Eight times `2305843009213693952` is 2^64, so for an `unsigned long *` `q` the
address of `q[2305843009213693952]` is the address of `q[0]`. `same_word` is
called with one address under both spellings and returns 1. Its contract said 0,
from element addresses said to differ whenever their indices do.

```c filename=wrap.c
int same_word(unsigned long *q, unsigned long a) { return (unsigned long *)a == q; }
int caller(unsigned long *q) { return same_word(q, (unsigned long)q); }
```

```click
verifying "wrap.c";
import click::integer;

int32 same_word(uint64* q, uint64 a) {
    requires a == address(q + 2305843009213693952u64);
    ensures result == 0;
} by {
    have q + 2305843009213693952u64 != q;
    step_until(function.exit);
    close();
}

int32 caller(uint64* q) {
    ensures result == 0;
} by {
    apply(integer::uint64_pointer_add_address_uint64(q, 2305843009213693952u64));
    have address(q + 2305843009213693952u64) == address(q);
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `(q + 2305843009213693952u64) != q`
```
