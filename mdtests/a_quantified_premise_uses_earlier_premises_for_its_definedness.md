# A quantified premise uses the earlier premises for its definedness

A partial operation under a quantifier owes its evaluation requirement where
the quantified fact is stated. When the requirement does not depend on the
bound variable, the earlier premises settle it before the quantifier wraps the
body, exactly as they would outside a quantifier. Here `d != 0` settles the
divisor of every remainder, and `1 <= k` settles that `k - 1` is an `int32`,
for every `x`. Restating the fact for `instantiate` is checked the same way.

```click
theorem remainder_under_forall(d: Integer) {
    requires d != 0;
    requires forall (x: uint64) { 0 <= truncating_remainder(to_integer(x), d) };
    ensures 0 <= truncating_remainder(5, d) by {
        instantiate(forall (x: uint64) { 0 <= truncating_remainder(to_integer(x), d) }, 5u64);
    }
}

theorem predecessor_under_forall(k: int32) {
    requires 1 <= k;
    requires forall (x: uint64) { 0 <= to_integer(x) + to_integer(k - 1) };
    ensures 0 <= to_integer(5u64) + to_integer(k - 1) by {
        instantiate(forall (x: uint64) { 0 <= to_integer(x) + to_integer(k - 1) }, 5u64);
    }
}
```

```expect
pass
```
