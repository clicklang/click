# A pointer match rejects nonzero integer arms

```click
spec enum Step { Next(int32*), Stay(int32*) }

theorem selected(s: Step, p: int32*) {
    requires s == Step::Next(p);
    ensures (match s { Step::Next(x) => x, Step::Stay(y) => 1 }) == p;
}
```

```expect
fail: needs a pointer in every arm
```
