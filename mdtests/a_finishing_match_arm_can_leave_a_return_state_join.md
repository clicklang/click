# A finishing return match leaves its interface

Only the continuing constructor owes the interface and the shared suffix.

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
    match old(c.model) ensuring { fact old(c.model) == Tri::Zero; } {
        Tri::Zero => { have old(c.model) == Tri::Zero; },
        Tri::One => { finish(); have old(c.model) == Tri::One by close(); },
        Tri::Other(value) => { finish(); have old(c.model) == Tri::Other(value) by close(); },
    }
    have old(c.model) == Tri::Zero by close();
    close();
}
```

```expect
pass
```
