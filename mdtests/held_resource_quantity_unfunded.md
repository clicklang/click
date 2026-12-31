# A bound on the old quantity cannot fund a new unit

```c filename=quantity.c
void change(int *p) { }
```

```click
verifying "quantity.c";
resource cell(p: int32*) { owns *p; }
resource bundle(p: int32*) {
    field amount: int32;
    owns amount of cell(p);
}
void change(int32* p) {
    owns s: bundle(p);
    ensures s.amount == 1;
} by {
    let { amount: n } = unfold(s);
    let s = fold(bundle(p), { amount: 1 });
    step_until(function.exit);
    close();
}
```

```expect
fail: fold requires ownership of the complete instance body
```
