# An unproved predicate of a pointer distance is refused

The premise states the predicate of the opposite distance, `p - q`. The
rewritten goal is about `q - p`, so the search must refuse it with an ordinary
report (`a_predicate_argument_rewritten_to_a_pointer_distance.md`).

```c filename=an_unproved_predicate_of_a_pointer_distance_is_refused.c
unsigned long remaining(const unsigned char *p, const unsigned char *q, unsigned long skipped) {
    unsigned long length = (unsigned long)(q - p) - skipped;
    return length;
}
```

```click
verifying "an_unproved_predicate_of_a_pointer_distance_is_refused.c";

predicate accepted(size: uint64) { size < 100u64 }

unsigned long remaining(const unsigned char *p, const unsigned char *q, unsigned long skipped) {
    let count: uint64;
    requires same_allocation(p, q);
    requires defined(q - p);
    requires ((q - p) as uint64) - skipped == count;
    requires defined(p - q);
    requires accepted((((p - q) as uint64) - skipped) + 1u64);
    ensures result == count;
} by {
    step();
    step();
    have program::length == count by { close(); }
    have to_integer(count) == to_integer(program::length) by { close(); }
    have accepted(count + 1u64) by {
        rewrite(to_integer(count), to_integer(program::length));
        close();
    }
    step_until(function.exit);
}
```

```expect
fail: could not establish `accepted(
```
