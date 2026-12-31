# A pointer match preserves more than the numeric address

```click
spec enum Step { Next(int32*), Stay(int32*) }

theorem selected(s: Step, p: int32*, q: int32*) {
    requires s == Step::Next(p);
    requires address(p) == address(q);
    ensures (match s { Step::Next(x) => x, Step::Stay(y) => y }) == q;
}
```

```expect
fail: could not establish `match s { Step::Next(x) => x, Step::Stay(y) => y } == q`
```
