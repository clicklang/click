# Bytes both branch arms keep written are written after it

Either call returns `*p` written, so the function returns `p[0..n]` as it took it.

```c filename=bytes_both_branch_arms_keep_written_are_written_after_it.c
void g(unsigned char *p);
void h(unsigned char *p);
void f(unsigned char *p, int n, int c) { if (c) { g(p); } else { g(p); } }
```

```click
verifying "bytes_both_branch_arms_keep_written_are_written_after_it.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void g(uint8* p) { owns *p; }
void f(uint8* p, int32 n, int32 c) { owns p[0..n]; requires 3 <= n; requires n <= 1000; } by { branch { true => { step(); } false => { step(); } }  step_until(function.exit); close(); }
```

```expect
pass
```
