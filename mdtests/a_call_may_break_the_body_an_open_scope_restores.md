# A call may break the body an open scope restores

`with(cell(p))` lends the exposed `*p` to `set`, which writes 7. The scope cannot
close: `cell(p)` stays listed while it is open, but it does not keep the cell's
old value across the call. The program returns 7.

```c filename=a_call_may_break_the_body_an_open_scope_restores.c
void set(int *p) {
    *p = 7;
}

int f(int *p) {
    set(p);
    return *p;
}
```

```click
verifying "a_call_may_break_the_body_an_open_scope_restores.c";

resource cell(p: int32*) {
    owns *p;
    fact *p == 0;
}

void set(int32* p) {
    owns *p;
    ensures *p == 7;
}

int32 f(int32* p) {
    owns cell(p);
    ensures result == 0;
} by {
    with(cell(p)) {
        step();
    }
    observe(cell(p));
    step();
    close();
}
```

```expect
fail: `fold(cell(p))` requires an exact body fact
```
