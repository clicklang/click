# A nested branch does not restore bytes an inner arm left unwritten

The inner join already holds `p[0]` as possibly unwritten. The outer one keeps that.

```c filename=a_nested_branch_does_not_restore_bytes_an_inner_arm_left_unwritten.c
void g(unsigned char *p);
void h(unsigned char *p);
void f(unsigned char *p, int n, int c) { if (c) { if (n == 5) { g(p); } else { h(p); } } else { g(p); } }
```

```click
verifying "a_nested_branch_does_not_restore_bytes_an_inner_arm_left_unwritten.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void g(uint8* p) { owns *p; }
void f(uint8* p, int32 n, int32 c) { owns p[0..n]; requires 3 <= n; requires n <= 1000; } by { branch { true => { branch { true => { step(); } false => { step(); } } } false => { step(); } } step_until(function.exit); close(); }
```

```expect
fail: has not initialized every byte of it
```
