# A callback may not return memory less often than its contract

`Positive` promises the cell for `n == 3`, and `keep` does not return it then.

```c filename=keep.c
int32 keep(int32 n, int32 *p);
```

```click
verifying "keep.c";

contract int32 Positive(int32 n, int32* p) {
    consumes p[0..1];
    if n > 0 { produces p[0..1]; }
}
extern int32 keep(int32 n, int32* p) {
    consumes p[0..1];
    if n > 5 { produces p[0..1]; }
}
theorem keep_is_positive() {
    ensures Positive(&keep) by { reveal(Positive(&keep)); close(); }
}
```

```expect
fail: contract-refinement proof does not establish `Positive(&keep)`
```
