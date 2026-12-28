# A loop in a `with` block whose `break` gives the open cell away is refused

`take` consumes `*p`, so the `break` leaves without the cell that the other
exit still owns. The view that opening `cell(p)` recorded gives no exit the
right to read or restore it.

```c filename=take.c
void take(int *p);
void f(int *p, int n) {
    while (n) { take(p); break; }
}
```

```click
verifying "take.c";

resource cell(p: int32*) { owns *p; }

extern void take(int32* p) {
    consumes *p;
}

void f(int32* p, int32 n) {
    owns cell(p);
} by {
    with (cell(p)) { loop { decreases 1; } }
    step_until(function.exit);
    close();
}
```

```expect
fail: resource ownership
```
