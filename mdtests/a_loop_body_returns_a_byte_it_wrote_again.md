# A loop body returns a byte it wrote again

The store after `h` writes the byte `h` may have left unwritten, so every pass starts
with `p[0..n]` written.

```c filename=a_loop_body_returns_a_byte_it_wrote_again.c
void h(unsigned char *p);
void f(unsigned char *p, int n, int c) { int i; int j; i = 0; while (i < n) { p[i] = 7; i = i + 1; } j = 0; while (j < 3) { h(p); p[0] = 1; j = j + 1; } }
unsigned char top(void) { unsigned char a[3]; f(a, 3, 1); return a[0]; }
```

```click
verifying "a_loop_body_returns_a_byte_it_wrote_again.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
void f(uint8* p, int32 n, int32 c) { consumes uninitialized(p[0..n]); produces p[0..n]; requires 3 <= n; requires n <= 1000; } by { step_until(loop(0).entry); loop { decreases to_integer(n) - to_integer(i); invariant 0 <= i and i <= n; invariant forall (k: int32) { 0 <= k and k < i implies defined(p[k]) }; owns p[0..n]; initialize by close(); maintain by { step(); step(); close(); } } step(); loop { decreases 3 - to_integer(j); invariant 0 <= j and j <= 3; owns p[0..n]; initialize by close(); maintain by { step(); step(); step(); close(); } } step_until(function.exit); close(); }
uint8 top() { ensures 0 == 0; }
```

```expect
pass
```
