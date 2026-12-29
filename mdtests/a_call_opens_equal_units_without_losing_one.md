# A call opens equal units without losing one

The caller holds two of `w(0)` and lends the `t(0)` inside one. Both are held
again at the exit.

```c filename=a_call_opens_equal_units_without_losing_one.c
void lend(void);
void g(void) { lend(); }
```

```click
verifying "a_call_opens_equal_units_without_losing_one.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
extern void lend() { owns t(0); }
void g() { owns 2 of w(0); }
```

```expect
pass
```
