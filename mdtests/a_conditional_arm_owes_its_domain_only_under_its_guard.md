# A conditional arm owes its domain only where its guard selects it

An `if` evaluates one arm, so an arm's evaluation domain is owed only where
the condition selects it, as the right side of `implies` and `or` is. A
shift guarded by a count below the width makes a pure function total: its
definition unfolds without a premise, and a stated conditional needs none.
An Integer `if` scopes its arms the same way, here for
`truncating_quotient`, which still requires a nonzero divisor.

```click
function shifted_or_zero(a: uint64, d: uint64) -> uint64 {
    if d < 64u64 { a << d } else { 0u64 }
}

function zero_or_shifted(a: uint64, d: uint64) -> uint64 {
    if d >= 64u64 { 0u64 } else { a << d }
}

theorem unfolds_without_a_count_premise(a: uint64, d: uint64) {
    ensures shifted_or_zero(a, d) == shifted_or_zero(a, d) by {
        reveal(shifted_or_zero(a, d)); rewrite(shifted_or_zero(a, d), ((if d < 64u64 { (a << d) } else { 0u64 }) as uint64));
        close();
    }
}

theorem the_else_arm_is_guarded_too(a: uint64, d: uint64) {
    ensures zero_or_shifted(a, d) == zero_or_shifted(a, d) by {
        reveal(zero_or_shifted(a, d)); rewrite(zero_or_shifted(a, d), ((if d >= 64u64 { 0u64 } else { (a << d) }) as uint64));
        close();
    }
}

theorem a_stated_conditional_needs_no_premise(a: uint64, d: uint64) {
    ensures (if d < 64u64 { a << d } else { 0u64 }) == (if d < 64u64 { a << d } else { 0u64 }) by {
        close();
    }
}

theorem an_integer_conditional(a: Integer, d: Integer) {
    ensures (if d != 0 { truncating_quotient(a, d) } else { 0 }) == (if d != 0 { truncating_quotient(a, d) } else { 0 }) by {
        close();
    }
}
```

```expect
pass
```
