# A pointer match respects a shadowed parameter

```click
spec enum Step { Next(int32*), Stay(int32*) }

theorem selected(p: int32*, q: int32*, s: Step) {
    requires s == Step::Next(q);
    requires p != q;
    ensures (match s { Step::Next(p) => p, Step::Stay(y) => y }) == p;
}
```

```expect
fail: could not establish `match s { Step::Next(p) => p, Step::Stay(y) => y } == p`
```
