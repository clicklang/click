# A low bit through an equal word takes a widened constant

`b`'s low bit is stated against an `int32` specification value, so the fact
holds `(b & 1u64) == zero() as uint64`, and `reveal(zero())` adds
`zero() == 0`. The C branch reads `a & 1`, and `a == b`. Deciding it takes
three links in one checked query: `a & 1` is in the class of `b & 1` by
congruence, that class holds the widening of `zero()`, and the widening of
an `int32` class whose constant is `0` is the word `0`. The equality graph
folds a 32-to-64-bit widening of a constant class into its extended word
(sign-extended from a signed source, zero-extended from an unsigned one), so
the branch is decided with no proof search.

```c filename=low_bit.c
int lowbit(unsigned long a, unsigned long b) {
    if (a & 1)
        return 1;
    return 0;
}
```

```click
verifying "low_bit.c";
function zero() -> int32 { 0 }
int lowbit(uint64 a, uint64 b) {
    requires a == b;
    requires (b & 1) == zero();
    ensures result == 0;
} by {
    reveal(zero());
    step_until(function.exit);
}
```

```expect
pass
```
