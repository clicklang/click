# A positive nested quantity cannot hide a second owner

One cell inside the bundle and one outside it would both own the same
integer. The count alone suffices to check this before opening the bundle.

```c filename=quantity.c
void duplicate(int *p) { }
```

```click
verifying "quantity.c";
resource cell(p: int32*) { owns *p; }
resource bundle(p: int32*) {
    field amount: int32;
    owns amount of cell(p);
}
void duplicate(int32* p) {
    owns s: bundle(p);
    requires s.amount > 0;
    owns cell(p);
}
```

```expect
fail: overlapping owned memory resource facts
```
