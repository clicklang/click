# A folded global a call returns in a record keeps no earlier value

The caller gives `box(&file::s)` to `pass` and gets it back through the returned
record. The contract does not say that `s` is unchanged, so the value 10 is gone.

```c filename=a_folded_global_a_call_returns_in_a_record_keeps_no_earlier_value.c
int s;
struct slot { int *p; };
struct slot pass(int *x);
int f(void) {
    struct slot w;
    s = 10;
    w = pass(&s);
    return s;
}
```

```click
verifying "a_folded_global_a_call_returns_in_a_record_keeps_no_earlier_value.c" as file;

resource box(q: int32*) { owns *q; }

extern struct slot pass(int32* x) {
    consumes box(x);
    produces box(result.p);
    ensures result.p == x;
}

int32 f() {
    consumes box(&file::s);
    ensures result == 10;
} by {
    step();
    with (box(&file::s)) { step(); }
    step();
    unfold(box(&file::s));
    step_until(function.exit);
    close();
}
```

```expect
fail: result == 10
```
