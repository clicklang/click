# A byte returned unwritten does not shorten an unwritten range

Nobody writes `p[1..n]`. That `h` may leave `p[0]` unwritten and `f` then stores it says
nothing about the rest.

```c filename=a_byte_returned_unwritten_does_not_shorten_an_unwritten_range.c
void h(unsigned char *p);
void f(unsigned char *p, int n) { p[0] = 5; h(p); p[0] = 1; }
unsigned char top(void) { unsigned char a[3]; f(a, 3); return a[0]; }
```

```click
verifying "a_byte_returned_unwritten_does_not_shorten_an_unwritten_range.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
void f(uint8* p, int32 n) { consumes uninitialized(p[0..n]); produces p[0..n]; requires 3 <= n; requires n <= 1000; } by { step_until(function.exit); close(); }
uint8 top() { ensures 0 == 0; }
```

```expect
fail: the function produces `p[0..n]` as initialized memory, but has not initialized every byte of it
```
