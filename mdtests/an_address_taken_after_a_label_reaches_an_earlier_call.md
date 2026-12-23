# A backward `goto` carries an address to an earlier call

The `goto` form of the loop in
`an_address_taken_later_in_a_loop_reaches_an_earlier_call.md`.

```c filename=order.c
static int bump(int *p) { *p = 5; return 1; }
int f(int i) {
    int x = 1;
    int *q = 0;
    int r = 0;
again:
    if (i == 0) { return r; }
    if (i == 1) { r = x + bump(q); }
    q = &x;
    i = i - 1;
    goto again;
}
```

```click
verifying "order.c";
int32 f(int32 i) { requires i == 2; ensures result == 6; } by { step_until(loop); }
```

```expect
fail: placeholder
```
