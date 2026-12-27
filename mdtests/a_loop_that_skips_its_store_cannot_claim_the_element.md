# A loop that skips its store cannot claim the element

The body advances the index without a store, so the claim cannot reach the new
bound.

```c filename=a_loop_that_skips_its_store_cannot_claim_the_element.c
int f(int *p, int n) { int i; i = 0; while (i < n) { i = i + 1; } return p[0]; }
```

```click
verifying "a_loop_that_skips_its_store_cannot_claim_the_element.c";
int32 f(int32* p, int32 n) { consumes uninitialized(p[0..n]); produces p[0..n]; requires 2 < n; requires n <= 1000; } by { step(); step(); loop l { decreases to_integer(n) - to_integer(i); invariant 0 <= i and i <= n; invariant forall (k: int32) { 0 <= k and k < i implies defined(p[k]) }; owns p[0..n]; initialize by close(); maintain by { step(); close(); } } step(); close(); }
```

```expect
fail: did not prove every invariant obligation
```
