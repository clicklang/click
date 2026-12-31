# A symbolic match can produce a pointer

```click
spec enum Step { Next(int32*), Stay(int32*) }

function pointer(s: Step) -> int32* {
    match s { Step::Next(x) => x, Step::Stay(y) => y }
}

theorem chosen(s: Step, p: int32*) {
    requires s == Step::Stay(p);
    requires p != 0;
    ensures pointer(s) == p by { reveal(pointer(s)); close(); }
    ensures (match s { Step::Next(x) => x, Step::Stay(y) => y }) != 0;
    ensures (match s { Step::Next(x) => x, Step::Stay(y) => y }) + 1 == p + 1;
    ensures *(match s { Step::Next(x) => x, Step::Stay(y) => y }) == *p;
    ensures (match s { Step::Next(x) => x, Step::Stay(y) => y + 3 }) == p + 3;
}

theorem rewritten(s: Step, t: Step, p: int32*) {
    requires s == t;
    requires t == Step::Next(p);
    ensures (match s { Step::Next(x) => x, Step::Stay(y) => y }) == p by {
        have s == Step::Next(p);
        rewrite(s, Step::Next(p));
        close();
    }
}

theorem nested(s: Step, t: Step, p: int32*, q: int32*) {
    requires s == Step::Stay(q);
    requires t == Step::Next(p);
    ensures (match s {
        Step::Next(x) => x,
        Step::Stay(y) => match t { Step::Next(x) => y, Step::Stay(z) => z },
    }) == q;
}

theorem congruent(s: Step, t: Step, p: int32*, q: int32*) {
    requires s == t;
    requires p == q;
    ensures (match s { Step::Next(x) => x, Step::Stay(y) => p })
         == (match t { Step::Next(a) => a, Step::Stay(b) => q });
}

spec enum Link { Next(int32*), End }

function nullable(s: Link) -> int32* {
    match s { Link::End => 0, Link::Next(x) => x }
}

theorem end_is_null(s: Link) {
    requires s == Link::End;
    ensures nullable(s) == 0 by { reveal(nullable(s)); close(); }
}
```

```expect
pass
```
