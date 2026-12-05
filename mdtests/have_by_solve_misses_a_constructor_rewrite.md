# A constructor getter uses the matched model equality

The matched constructor and the owned model denote the same value, so the
shared equality closure supplies the getter fact to `close()`.

```c filename=have_by_solve_misses_a_constructor_rewrite.c
void touch(int32 n) {
}
```

```click
verifying "have_by_solve_misses_a_constructor_rewrite.c";

spec enum Walk { At(Integer, Walk), Done }

function black(w: Walk) -> int32 decreases w {
    match w { Walk::At(wd, rest) => black(rest), Walk::Done => 1 }
}

resource token(k: int32) {
    field model: Walk;
}

void touch(int32 n) {
    owns c: token(n);
    requires black(c.model) == 1;
    ensures 1 == 1;
} by {
    match c.model {
        Walk::At(wd, rest) => {
            have black(Walk::At(wd, rest)) == 1 by close();
            step();
            step();
            close();
        },
        Walk::Done => {
            step();
            step();
            close();
        },
    }
}
```

```expect
pass
```
