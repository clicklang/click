# A byte a call unwrote is not written by an earlier loop

The loop fills `p[0..n]`. `h` then takes `p[0..1]` and may hand it back unwritten, so
`f` cannot produce the whole range: the claim the loop made ends with the bytes `h` took.

```c filename=a_byte_a_call_unwrote_is_not_written_by_an_earlier_loop.c
void h(unsigned char *p);
void f(unsigned char *p, int n) { int i; i = 0; while (i < n) { p[i] = 7; i = i + 1; } h(p); }
unsigned char top(void) { unsigned char a[3]; f(a, 3); return a[0]; }
```

```click
verifying "a_byte_a_call_unwrote_is_not_written_by_an_earlier_loop.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
void f(uint8* p, int32 n) { consumes uninitialized(p[0..n]); produces p[0..n]; requires 3 <= n; requires n <= 1000; } by { step_until(loop(0).entry); loop { decreases to_integer(n) - to_integer(i); invariant 0 <= i and i <= n; invariant forall (k: int32) { 0 <= k and k < i implies defined(p[k]) }; owns p[0..n]; initialize by close(); maintain by { step(); step(); close(); } } step_until(function.exit); close(); }
uint8 top() { ensures 0 == 0; }
```

```expect
fail: the function produces `p[0..n]` as initialized memory, but has not initialized every byte of it
```
