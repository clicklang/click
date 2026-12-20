# A lambda that captures the endpoint changes the prefix

The shorter call uses a different step function. The closer cannot
derive this equation by extending the prefix.

```click
function captured_end(lo: uint64, hi: uint64) -> Integer {
    let step = |acc: Integer, k: uint64| -> Integer { acc + to_integer(hi) };
    (lo..hi).fold(0, step)
}

theorem not_a_predecessor_call(lo: uint64, hi: uint64) {
    requires lo <= hi;
    requires hi < 18446744073709551615u64;
    ensures captured_end(lo, hi + 1u64) == captured_end(lo, hi) + to_integer(hi) by {
        close();
    }
}
```

```expect
fail: could not establish `captured_end
```
