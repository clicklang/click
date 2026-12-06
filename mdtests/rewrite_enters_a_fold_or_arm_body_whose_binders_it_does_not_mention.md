# `rewrite` enters a fold or arm body whose binders it does not mention

An exact Integer `rewrite(a, b)` substitutes inside a range fold's step and a
`match` arm's body, as it does under a quantifier, when neither side of the
equality mentions that body's binders (the fold's accumulator and index, or the
arm's bindings). Such an equality is closed over the binders: none of its
occurrences inside is bound, and the replacement captures nothing. An equality
that mentions a binder is refused, naming the binder; replacing an exact whole
fold enters no binder.

```click
spec enum Choice {
    Some(Integer),
    None,
}

theorem rewrite_inside_a_fold_step(a: Integer, b: Integer) {
    requires a == b;
    ensures (0..3).fold(0, |acc, k| { acc + a }) ==
        (0..3).fold(0, |acc, k| { acc + b }) by {
        rewrite(a, b);
        close();
    }
}

theorem rewrite_inside_a_match_arm(a: Integer, b: Integer, c: Choice) {
    requires a == b;
    ensures (match c {
        Choice::Some(v) => v + a,
        Choice::None => a,
    }) == (match c {
        Choice::Some(v) => v + b,
        Choice::None => b,
    }) by {
        rewrite(a, b);
        close();
    }
}
```

```expect
pass
```
