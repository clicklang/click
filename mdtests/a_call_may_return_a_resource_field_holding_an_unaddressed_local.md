# A call can give back a resource field holding an unaddressed local

The proof stores `&i` in `held.link` and lends `held` to `id()`. The field it
gets back is an unknown pointer that may still be `&i`.

```c filename=f.c
void id(void) {}

int f(void) {
    int i;
    i = 1;
    id();
    return i;
}
```

```click
verifying "f.c";

resource token() { field link: int32*; }

void id() {
    owns held: token();
}

int32 f() {
    ensures result == 1;
} by {
    step();
    step();
    let held = fold(token(), { link: &i });
    step();
    have held.link != &i by { close(); }
    unfold(held);
    step();
    close();
}
```

```expect
fail: could not establish `held.link != &i`
```
