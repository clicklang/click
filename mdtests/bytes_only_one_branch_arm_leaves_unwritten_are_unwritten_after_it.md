# Bytes only one branch arm leaves unwritten are unwritten after it

`g` keeps `*p` written and `h` may not, so after the join `p[0]` may be unwritten.

```c filename=bytes_only_one_branch_arm_leaves_unwritten_are_unwritten_after_it.c
void g(unsigned char *p);
void h(unsigned char *p);
void f(unsigned char *p, int n, int c) { if (c) { g(p); } else { h(p); } }
```

```click
verifying "bytes_only_one_branch_arm_leaves_unwritten_are_unwritten_after_it.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void g(uint8* p) { owns *p; }
void f(uint8* p, int32 n, int32 c) { owns p[0..n]; requires 3 <= n; requires n <= 1000; } by { branch { true => { step(); } false => { step(); } }  step_until(function.exit); close(); }
```

```expect
fail: has not initialized every byte of it
```
