# A pointer match cannot assume a constructor

```click
spec enum Step { Next(int32*), Stay(int32*) }

theorem selected(p: int32*, s: Step) {
    ensures (match s { Step::Next(x) => x, Step::Stay(y) => p }) == p;
}
```

```expect
fail: could not establish `match s { Step::Next(x) => x, Step::Stay(y) => p } == p`
```
