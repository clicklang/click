# A predicate argument is rewritten to a word computed from a pointer distance

`rewrite` by an `Integer` equality can put a word computed from a pointer
distance into a predicate's argument. The goal it leaves is an ordinary fact:
it closes when a premise states it, and is refused when none does
(`an_unproved_predicate_of_a_pointer_distance_is_refused.md`). Looking the goal
up once panicked, because the fact's hash needed a native value and the
rewritten argument has none.

```c filename=a_predicate_argument_rewritten_to_a_pointer_distance.c
unsigned long remaining(const unsigned char *p, const unsigned char *q, unsigned long skipped) {
    unsigned long length = (unsigned long)(q - p) - skipped;
    return length;
}
```

```click
verifying "a_predicate_argument_rewritten_to_a_pointer_distance.c";

predicate accepted(size: uint64) { size < 100u64 }

unsigned long remaining(const unsigned char *p, const unsigned char *q, unsigned long skipped) {
    let count: uint64;
    requires same_allocation(p, q);
    requires defined(q - p);
    requires ((q - p) as uint64) - skipped == count;
    requires accepted((((q - p) as uint64) - skipped) + 1u64);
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
pass
```
