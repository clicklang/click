# A nested match proves constructor equations inside a finishing arm

Each constructor arm proves its equation. The enclosing proof `if`
finishes both sides separately.

```c filename=tactics_after_a_nested_post_execution_match_continue_each_path.c
int read(int* p) { return *p; }
```

```click
verifying "tactics_after_a_nested_post_execution_match_continue_each_path.c";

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
    if (result > 0) {
        finish();
        match old(c.model) {
            Tri::Zero => { have old(c.model) == Tri::Zero; },
            Tri::One => { have old(c.model) == Tri::One; },
            Tri::Other(value) => { have old(c.model) == Tri::Other(value); },
        }
    } else {
        finish();
        close();
    }
}
```

```expect
pass
```
