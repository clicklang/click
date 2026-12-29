# A fold beside a hidden pointer checks the field it is given

Nothing says that `a->k` is 3.

```c filename=t.c
struct o {
    int k;
    unsigned long word;
};

void f(struct o *a) {
    return;
}
```

```click
verifying "t.c";

resource r(o: struct o*) {
    field q: int32;
    let t: struct o* where aligned(t, 8) and o->word == address(t) + (o->word & 1);
    owns *o;
    fact o->k == q;
}

void f(struct o* a) {
    owns h: r(a);
    ensures 0 == 0;
} by {
    let { q: q0, t: t0 } = unfold(h);
    let h = fold(r(a), { q: 3 });
    step_until(function.exit);
    close();
}
```

```expect
fail: fact 2 of 2 of the resource body is not established
```
