# Substitution under a fold and a match

A free argument can change by a proved equality. The loop accumulator,
index and payload each keep their own scope even when spelled differently.
The scrutinee and the length are unknown, so no arm or iteration can be
selected to prove the result. Checking with search disabled ensures this
uses congruence directly. A search for an explicit `rewrite(a, b)` could
otherwise prove the same statement without using congruence under a binder.

```click checked-only
spec enum Choice {
    Some(Integer),
    None,
}

theorem equal_steps(a: Integer, b: Integer, hi: int32, choice: Choice) {
    requires a == b;
    ensures (0..hi).fold(0, |acc, i| {
        acc + match choice {
            Choice::Some(value) => value + a,
            Choice::None => to_integer(i),
        }
    }) == (0..hi).fold(0, |sum, j| {
        sum + match choice {
            Choice::Some(item) => item + b,
            Choice::None => to_integer(j),
        }
    }) by {
        close();
    }
}

termination by { check_termination_callbacks(); close(); }
```

```expect
pass
```
