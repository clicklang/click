# An element of a range a call wrote is lent

`init` writes `p[0..n]`. Lending `p[1]` splits the range in three, and `f` still returns
all of it as written.

```c filename=an_element_of_a_range_a_call_wrote_is_lent.c
void h(unsigned char *p);
void g(unsigned char *p);
void init(unsigned char *p, int n);
void f(unsigned char *p, int n, int j) { init(p, n); g(p + 1); }
```

```click
verifying "an_element_of_a_range_a_call_wrote_is_lent.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void g(uint8* p) { owns *p; }
extern void init(uint8* p, int32 n) { consumes uninitialized(p[0..n]); produces p[0..n]; requires 0 <= n; }
void f(uint8* p, int32 n, int32 j) { consumes uninitialized(p[0..n]); produces p[0..n]; requires 3 <= n; requires n <= 1000; requires 0 <= j; requires j < n; } by { step_until(function.exit); close(); }
```

```expect
pass
```
