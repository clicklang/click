# a failing `deduce()` says it reads no context

`deduce()` plans from the goal's own terms. The bound on
`x` below is in the context, but the empty list never reads it, so the step
fails. The failure says that no premises were listed and points at `using`,
rather than calling an empty list "the listed premises". Writing
`deduce(0 <= x, x <= 10)` proves the same goal.

```click
theorem bare_arithmetic_reads_no_context(x: int32) {
    requires 0 <= x;
    requires x <= 10;
    ensures x + 1 <= 11 by {
        deduce();
    }
}
```

```expect
fail: `deduce()` reads no facts from the context, so pass the facts the goal depends on as arguments
```
