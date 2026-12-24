# A range with a computed `uint64` bound includes items past `INT_MAX`

`n` is three billion, so the range holds items that no `int32` reaches and the
fact is false of them: the resource cannot be folded.

```c filename=small.c
int f(int *p, unsigned long n) { return 0; }
```

```click
verifying "small.c";
resource small(p: int32*, n: uint64) {
    owns p[0u64..n + 1u64];
    fact (0..n + 1u64).all(|k| { k < 2147483648u64 });
}

int32 f(int32* p, uint64 n) {
    consumes p[0u64..n + 1u64];
    produces small(p, n);
    requires n == 3000000000u64;
    ensures result == 0;
} by {
    step_until(function.exit);
    fold(small(p, n));
    close();
}
```

```expect
fail: unproved obligation
```
