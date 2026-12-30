# A filling loop claims the elements it wrote

The invariant states the first `i` elements written. The head records that as a
claim on the clause holding them, so the back edge owes only the element the
body stored, and the claim covers the whole range at the return.

```c filename=a_filling_loop_claims_the_elements_it_wrote.c
int f(int *p, int n) { int i; i = 0; while (i < n) { p[i] = 7; i = i + 1; } return p[0]; }
```

```click
verifying "a_filling_loop_claims_the_elements_it_wrote.c";
int32 f(int32* p, int32 n) { consumes uninitialized(p[0..n]); produces p[0..n]; requires 2 < n; requires n <= 1000; } by { step(); step(); loop l { decreases to_integer(n) - to_integer(i); invariant 0 <= i and i <= n; invariant forall (k: int32) { 0 <= k and k < i implies defined(p[k]) }; owns p[0..n]; initialize by close(); maintain by { step(); step(); close(); } } step(); close(); }
```

```expect
pass
```
