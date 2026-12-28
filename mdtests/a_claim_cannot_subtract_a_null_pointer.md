# A claim cannot subtract a null pointer

`q - s` has no value when `q` is null, so a claim about it does not hold
vacuously.

```c filename=a_claim_cannot_subtract_a_null_pointer.c
int f(int *q, int *s) { return 1; }
```

```click
verifying "a_claim_cannot_subtract_a_null_pointer.c";

int32 f(int32* q, int32* s) {
    requires q == 0;
    ensures (q - s) >= 0i64 and result == 5;
}
```

```expect
fail: every evaluation path ended in undefined behavior
```
