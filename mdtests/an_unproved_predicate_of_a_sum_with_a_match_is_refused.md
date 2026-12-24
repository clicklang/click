# An unproved predicate of a sum with a match operand is refused

The premise's `match` gives 1 for an empty list and the goal's gives 0, so the
premise is another fact. The search refuses the goal with an ordinary report
(`a_predicate_of_a_sum_with_a_match_is_looked_up.md`).

```click
import click::list;

predicate accepted(size: uint64) { size < 100u64 }

theorem other_arm(xs: List<uint64>, n: uint64) {
    requires accepted(n + match xs { List::Nil => 1u64, List::Cons(value, tail) => value });
    ensures accepted(n + match xs { List::Nil => 0u64, List::Cons(value, tail) => value }) by {
        close();
    }
}
```

```expect
fail: could not establish `accepted(
```
