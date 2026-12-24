# A resource field can hold the address of a local the C never takes

The proof stores `&i` in `held.link`. After the loop the field is an unknown
pointer that may still be `&i`, so the two are not known to differ.

```c filename=f.c
int f(int k, int m) {
    int i;
    i = 1;
    while (k > 0) {
        k = k - 1;
    }
    return i;
}
```

```click
verifying "f.c";
resource token() { field link: int32*; }

int32 f(int32 k, int32 m) {
    requires k >= 0;
    ensures m < 0;
} by {
    step();
    step();
    let held = fold(token(), { link: &i });
    loop {
        owns held: token();
        invariant k >= 0;
        invariant held.link == &i or m < 0;
        decreases k;
        maintain by { step(); close(); }
    }
    have held.link != &i by { close(); }
    unfold(held);
    step();
    close();
}
```

```expect
fail: could not establish `held.link != &i`
```
