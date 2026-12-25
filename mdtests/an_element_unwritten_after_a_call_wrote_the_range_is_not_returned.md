# An element unwritten after a call wrote the range is not returned

`init` writes `p[0..n]`, but `h` may leave `p[1]` unwritten. The pieces on either side
do not speak for it.

```c filename=an_element_unwritten_after_a_call_wrote_the_range_is_not_returned.c
void h(unsigned char *p);
void g(unsigned char *p);
void init(unsigned char *p, int n);
void f(unsigned char *p, int n, int j) { init(p, n); h(p + 1); }
```

```click
verifying "an_element_unwritten_after_a_call_wrote_the_range_is_not_returned.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void g(uint8* p) { owns *p; }
extern void init(uint8* p, int32 n) { consumes uninitialized(p[0..n]); produces p[0..n]; requires 0 <= n; }
void f(uint8* p, int32 n, int32 j) { consumes uninitialized(p[0..n]); produces p[0..n]; requires 3 <= n; requires n <= 1000; requires 0 <= j; requires j < n; } by { step_until(function.exit); close(); }
```

```expect
fail: the function produces `p[0..n]` as initialized memory, but has not initialized every byte of it
```
