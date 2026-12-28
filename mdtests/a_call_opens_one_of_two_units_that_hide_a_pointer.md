# A call opens one of two units that hide a pointer

Each unit hides its own pointer, so opening one leaves the other folded.

```c filename=a_call_opens_one_of_two_units_that_hide_a_pointer.c
void lend(void);
void g(void) { lend(); }
```

```click
verifying "a_call_opens_one_of_two_units_that_hide_a_pointer.c";
abstract resource t(k: int32);
resource r(k: int32) {
    let q: int32* where 0 == 0;
    owns q[0..1];
    owns t(k);
}
extern void lend() { owns t(0); }
void g() {
    owns 2 of r(0);
} by {
    unfold(r(0));
    step();
    fold(r(0));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
