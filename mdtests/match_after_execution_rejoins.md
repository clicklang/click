# A bare return match rejoins

Each constructor arm establishes its local description at the return. The
continuation checks the common contract over the returned state.

```c filename=match_after_execution_rejoins.c
int read(int* p) { return *p; }
```

```click
verifying "match_after_execution_rejoins.c";

spec enum Tri { Zero, One, Other(int) }

resource cell(p: int*) {
    field model: Tri;
    owns p[0..1];
}

int read(int* p) {
    owns c: cell(p);
    ensures result == p[0];
    ensures c.model == old(c.model);
} by {
    step_until(function.exit);
    match old(c.model) {
        Tri::Zero => { have old(c.model) == Tri::Zero; },
        Tri::One => { have old(c.model) == Tri::One; },
        Tri::Other(value) => { have old(c.model) == Tri::Other(value); },
    }
    close();
}
```

```expect
pass
```
