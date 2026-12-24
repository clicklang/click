# A predicate of a pointer's address is a cited premise

A predicate argument written `q as uint64` keeps the pointer it was computed
from. `close()` opens the premise by its written form, `accepted(q as uint64)`,
to prove the same predicate of an equal number, both from the equality and
after a rewrite by it. The search once stopped with an internal error because
such a premise had no written form. A predicate of another pointer's address
proves nothing here
(`a_predicate_of_another_pointer_address_is_refused.md`).

```c filename=a_predicate_of_a_pointer_address_is_a_cited_premise.c
unsigned long address(const unsigned char *q) {
    unsigned long n = (unsigned long)q;
    return n;
}
```

```click
verifying "a_predicate_of_a_pointer_address_is_a_cited_premise.c";

predicate accepted(size: uint64) { size < 100u64 }

unsigned long address(const unsigned char *q) {
    let count: uint64;
    requires count == (q as uint64);
    requires accepted(q as uint64);
    ensures result == count;
    ensures accepted(result);
} by {
    have accepted(count) by { close(); }
    have accepted(count) by {
        rewrite(count, q as uint64);
        close();
    }
    step_until(function.exit);
}
```

```expect
pass
```
