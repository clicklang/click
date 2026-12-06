# A written term with a fold or match equals its own copy

A range fold or `match` written twice lowers to one term wherever it occurs:
its binders are numbered by binding depth, not by how many binders the
proposition introduced before it. So `close()` proves a term equal to a copy
of itself when the fold sits in a conditional's branch or condition or in a
`match` arm, when the `match` sits in a fold, and when the two nest.

```click
spec enum Choice {
    Some(Integer),
    None,
}

theorem a_fold_in_a_branch(b: Integer) {
    ensures (if b > 0 { (0..2).fold(0, |acc, k| { acc + b }) } else { b }) ==
        (if b > 0 { (0..2).fold(0, |acc, k| { acc + b }) } else { b }) by {
        close();
    }
}

theorem a_fold_in_a_condition(b: Integer) {
    ensures (if (0..2).fold(0, |acc, k| { acc + b }) > 0 { 1 } else { 0 }) ==
        (if (0..2).fold(0, |acc, k| { acc + b }) > 0 { 1 } else { 0 }) by {
        close();
    }
}

theorem a_fold_in_a_match_arm(b: Integer, c: Choice) {
    ensures (match c {
        Choice::Some(v) => (0..2).fold(0, |acc, k| { acc + v + b }),
        Choice::None => b,
    }) == (match c {
        Choice::Some(v) => (0..2).fold(0, |acc, k| { acc + v + b }),
        Choice::None => b,
    }) by {
        close();
    }
}

theorem a_match_in_a_fold(b: Integer, c: Choice) {
    ensures (0..2).fold(0, |acc, k| { acc + match c { Choice::Some(v) => v, Choice::None => b } }) ==
        (0..2).fold(0, |acc, k| { acc + match c { Choice::Some(v) => v, Choice::None => b } }) by {
        close();
    }
}

theorem a_fold_in_an_arm_in_a_fold(b: Integer, c: Choice) {
    ensures (0..2).fold(0, |acc, k| {
        acc + match c {
            Choice::Some(v) => (0..2).fold(0, |inner, j| { inner + v + b }),
            Choice::None => b,
        }
    }) == (0..2).fold(0, |acc, k| {
        acc + match c {
            Choice::Some(v) => (0..2).fold(0, |inner, j| { inner + v + b }),
            Choice::None => b,
        }
    }) by {
        close();
    }
}
```

```expect
pass
```
