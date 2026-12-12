# A nested terminal match closes each return path in its own arm

Each constructor arm proves its equation and finishes the current return
proof. The enclosing proof `if` has its own else arm.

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
        match old(c.model) {
            Tri::Zero => { have old(c.model) == Tri::Zero; close(); },
            Tri::One => { have old(c.model) == Tri::One; close(); },
            Tri::Other(value) => { have old(c.model) == Tri::Other(value); close(); },
        }
    } else {
        close();
    }
}
```

```expect
pass
```
