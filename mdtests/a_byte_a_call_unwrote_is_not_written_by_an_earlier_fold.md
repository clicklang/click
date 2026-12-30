# A byte a call unwrote is not written by an earlier fold

Folding and unfolding `buf` shows `p[0..i + 1]` written. `h` then takes `p[i..i + 1]` and
may hand it back unwritten, so the last fold is refused.

```c filename=a_byte_a_call_unwrote_is_not_written_by_an_earlier_fold.c
void h(unsigned char *p);
void f(unsigned char *p, int i, int n) { p[i] = 1; h(p + i); }
unsigned char top(void) { unsigned char a[2]; f(a, 0, 2); return a[0]; }
```

```click
verifying "a_byte_a_call_unwrote_is_not_written_by_an_earlier_fold.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
resource buf(p: uint8*, n: int32, c: int32) { fact 0 <= n; fact n <= c; owns p[0..n]; owns uninitialized(p[n..c]); }
void f(uint8* p, int32 i, int32 n) { requires 0 <= i; requires i < n; requires n <= 100; consumes buf(p, i, n); produces buf(p, i + 1, n); ensures 0 == 0; } by { unfold(buf(p, i, n)); step_until(call(0).entry); fold(buf(p, i + 1, n)); unfold(buf(p, i + 1, n)); step(); step_until(function.exit); fold(buf(p, i + 1, n)); close(); }
uint8 top() { ensures 0 == 0; } by { step_until(call(0).entry); fold(buf(&a[0], 0, 2)); step(); unfold(buf(&a[0], 1, 2)); step_until(function.exit); close(); }
```

```expect
fail: has not initialized every byte of it
```
