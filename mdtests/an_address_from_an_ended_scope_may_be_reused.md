# An address from an ended scope may be reused

`x` no longer exists when `y` is declared, so `y` may be stored where `x` was.

```c filename=an_address_from_an_ended_scope_may_be_reused.c
int f(void) {
    unsigned long before;
    {
        int x[2];
        x[0] = 0;
        before = (unsigned long)&x[1];
    }
    int y[2];
    y[0] = 0;
    return before == (unsigned long)&y[1];
}
```

```click
verifying "an_address_from_an_ended_scope_may_be_reused.c";

int32 f() { ensures result == 0; }
```

```expect
fail: result == 0
```
