# A resource may not view and own one cell through equal pointers

`two(a, b)` views `*a` and owns `*b`, so it only makes sense for two different
cells. Here `p == q`, and `f` owns that one cell. Folding would let the view and
the ownership of the same cell be stored side by side.

```c filename=main.c
int f(int *p, int *q) { return 0; }
```

```click
resource two(a: int32*, b: int32*) { views *a; owns *b; }
verifying "main.c";
int32 f(int32* p, int32* q) {
    owns *p;
    requires p == q;
    ensures result == 0;
} by {
    fold(two(p, q));
    unfold(two(p, q));
    step();
    close();
}
```

```expect
fail: `fold(two(p, q))` body views memory no borrow holds
```
