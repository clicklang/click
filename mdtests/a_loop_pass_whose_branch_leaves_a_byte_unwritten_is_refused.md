# A loop pass whose branch leaves a byte unwritten is refused

The next pass would start with `p[0]` unwritten where the loop claims `p[0..n]`.

```c filename=a_loop_pass_whose_branch_leaves_a_byte_unwritten_is_refused.c
void g(unsigned char *p);
void h(unsigned char *p);
void f(unsigned char *p, int n, int c) { int i; int j; i = 0; while (i < n) { p[i] = 7; i = i + 1; } j = 0; while (j < 3) { if (c) { g(p); } else { h(p); } j = j + 1; } }
```

```click
verifying "a_loop_pass_whose_branch_leaves_a_byte_unwritten_is_refused.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void g(uint8* p) { owns *p; }
void f(uint8* p, int32 n, int32 c) { consumes uninitialized(p[0..n]); produces p[0..n]; requires 3 <= n; requires n <= 1000; } by { step_until(loop(0).entry); loop { decreases to_integer(n) - to_integer(i); invariant 0 <= i and i <= n; invariant forall (k: int32) { 0 <= k and k < i implies defined(p[k]) }; owns p[0..n]; initialize by close(); maintain by { step(); step(); close(); } } step(); loop { decreases 3 - to_integer(j); invariant 0 <= j and j <= 3; owns p[0..n]; initialize by close(); maintain by { branch { true => { step(); } false => { step(); } } step(); close(); } } step_until(function.exit); close(); }
```

```expect
fail: the loop body leaves memory uninitialized
```
