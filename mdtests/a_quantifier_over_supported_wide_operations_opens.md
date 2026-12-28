# A quantifier over supported wide operations opens

The kernel compares, adds and narrows 128-bit values, so an existential over
them has a body to assume, and `defined(...)` of one states its range.

```click
theorem a_wide_witness_keeps_its_body(n: int128) {
    requires exists (x: int128) { x + 1 == n and x > 5 };
    ensures n > 6 by {
        let w = obtain(exists (x: int128) { x + 1 == n and x > 5 });
        close();
    }
}

theorem a_wide_existential_is_proved_by_a_witness() {
    ensures exists (x: uint128) { x == x } by {
        witness(3 as uint128);
        close();
    }
}

theorem unsigned_conjunction(a: uint128) {
    ensures defined(a & a) by { close(); }
    ensures exists (x: uint128) { (x & x) == x } by {
        witness(3 as uint128);
        close();
    }
}

theorem a_wide_narrowing_at_seven_is_defined(a: int128) {
    requires a == 7;
    ensures defined(a as int32) by { close(); }
}
```

```expect
pass
```
