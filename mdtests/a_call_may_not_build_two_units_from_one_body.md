# A call may not build two units from one body

Two of `w(0)` hold two of `t(0)`. One `t(0)` does not pay for them.

```c filename=a_call_may_not_build_two_units_from_one_body.c
void eat2(void);
void g(void) { eat2(); }
```

```click
verifying "a_call_may_not_build_two_units_from_one_body.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
extern void eat2() { consumes 2 of w(0); }
void g() { consumes t(0); }
```

```expect
fail: missing resource fact `owns w(0) (quantity 2)`
```
