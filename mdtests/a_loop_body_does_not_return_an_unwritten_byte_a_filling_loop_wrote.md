# A loop body does not return an unwritten byte a filling loop wrote

The first loop writes `p[0..n]`, so the second one holds it as written. `h` may leave
`p[0]` unwritten, and the next pass would read it.

```c filename=a_loop_body_does_not_return_an_unwritten_byte_a_filling_loop_wrote.c
void h(unsigned char *p);
void f(unsigned char *p, int n) { int i; int j; int r; i = 0; while (i < n) { p[i] = 7; i = i + 1; } r = 0; j = 0; while (j < 3) { r = p[0]; h(p); j = j + 1; } }
unsigned char top(void) { unsigned char a[3]; f(a, 3); return a[0]; }
```

```click
verifying "a_loop_body_does_not_return_an_unwritten_byte_a_filling_loop_wrote.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
void f(uint8* p, int32 n) { consumes uninitialized(p[0..n]); produces p[0..n]; requires 3 <= n; requires n <= 1000; } by { step_until(loop(0).entry); loop { decreases to_integer(n) - to_integer(i); invariant 0 <= i and i <= n; invariant forall (k: int32) { 0 <= k and k < i implies defined(p[k]) }; owns p[0..n]; initialize by close(); maintain by { step(); step(); close(); } } step(); step(); loop { decreases 3 - to_integer(j); invariant 0 <= j and j <= 3; owns p[0..n]; initialize by close(); maintain by { step(); step(); step();  close(); } } step_until(function.exit); close(); }
uint8 top() { ensures 0 == 0; }
```

```expect
fail: the loop body leaves memory uninitialized that a clause held as initialized at the loop head
```
