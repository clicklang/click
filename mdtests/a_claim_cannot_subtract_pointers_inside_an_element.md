# A claim cannot subtract pointers inside an element

The distance is known not to be a whole number of elements, so `q - s` has no
value and a claim about it does not hold vacuously.

```c filename=a_claim_cannot_subtract_pointers_inside_an_element.c
int f(int *q, int *s) { return 1; }
```

```click
verifying "a_claim_cannot_subtract_pointers_inside_an_element.c";

int32 f(int32* q, int32* s) {
    requires q != 0 and s != 0;
    requires (((address(q) - address(s)) as uint64) as int64) % 4i64 == 2i64;
    ensures (q - s) >= 0i64 and result == 5;
}
```

```expect
fail: every evaluation path ended in undefined behavior
```
