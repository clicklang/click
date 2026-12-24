# A statement expression's local does not answer for the global it hid

The statement expression ends the lifetime of its own `g`, so `return r * 10 + g`
reads the global, which holds 1. C returns 81, not 87.

```c filename=statement_expression.c
int g;
int f(void) {
    g = 1;
    int r = ({ int g = 7; g + 1; });
    return r * 10 + g;
}
```

```click
verifying "statement_expression.c";

int32 f() {
    owns g;
    ensures result == 87;
}
```

```expect
fail: `ensures result == 87` failed
```
