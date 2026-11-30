# A terminal return match refuses a shared continuation

Both constructors remain possible at function exit. Each arm of a bare
match must finish its return proof, so a closer after the match is refused.

```c filename=match_after_execution_that_would_fork_is_refused.c
int read(int* p) { return *p; }
```

```click
verifying "match_after_execution_that_would_fork_is_refused.c";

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
fail: a proof `match` without `ensuring` finishes its proof in each arm
```
