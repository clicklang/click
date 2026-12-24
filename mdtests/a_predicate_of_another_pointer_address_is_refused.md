# A predicate of another pointer's address is refused

The premise is about `p` and the goal is about the address of `q`, so the
search refuses the goal with an ordinary report
(`a_predicate_of_a_pointer_address_is_a_cited_premise.md`).

```c filename=a_predicate_of_another_pointer_address_is_refused.c
unsigned long address(const unsigned char *p, const unsigned char *q) {
    unsigned long n = (unsigned long)q;
    return n;
}
```

```click
verifying "a_predicate_of_another_pointer_address_is_refused.c";

predicate accepted(size: uint64) { size < 100u64 }

unsigned long address(const unsigned char *p, const unsigned char *q) {
    let count: uint64;
    requires count == (q as uint64);
    requires accepted(p as uint64);
    ensures result == count;
} by {
    have accepted(count) by { close(); }
    step_until(function.exit);
}
```

```expect
fail: could not establish `accepted(count)`
```
