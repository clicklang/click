# A byte a call unwrote is written again by a store

The store after `h` writes the one byte `h` may have left unwritten. The rest is still
written by the loop.

```c filename=a_byte_a_call_unwrote_is_written_again_by_a_store.c
void h(unsigned char *p);
void f(unsigned char *p, int n) { int i; i = 0; while (i < n) { p[i] = 7; i = i + 1; } h(p); p[0] = 1; }
unsigned char top(void) { unsigned char a[3]; f(a, 3); return a[0]; }
```

```click
verifying "a_byte_a_call_unwrote_is_written_again_by_a_store.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
void f(uint8* p, int32 n) { consumes uninitialized(p[0..n]); produces p[0..n]; requires 3 <= n; requires n <= 1000; } by { step_until(loop(0).entry); loop { decreases to_integer(n) - to_integer(i); invariant 0 <= i and i <= n; invariant forall (k: int32) { 0 <= k and k < i implies defined(p[k]) }; owns p[0..n]; initialize by close(); maintain by { step(); step(); close(); } } step_until(function.exit); close(); }
uint8 top() { ensures 0 == 0; }
```

```expect
pass
```
