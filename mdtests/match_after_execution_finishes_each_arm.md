# A `match` after execution finishes each arm

The first two constructors close the current claim. The `Other` arm proves
a fact about its own field binding. The implicit closer completes that
arm's proof and then proves the remaining claim for every constructor.

```c filename=match_after_execution_finishes_each_arm.c
int read(int* p) { return *p; }
```

```click
verifying "match_after_execution_finishes_each_arm.c";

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
        Tri::Zero => { close(); },
        Tri::One => { close(); },
        Tri::Other(value) => { have old(c.model) == Tri::Other(value); },
    }
}
```

```expect
pass
```
