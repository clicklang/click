# A rewrite leaves an available goal open for further proof steps

Revealing the wrapper supplies the defining equation. Rewriting uses it to turn the goal into the exact available premise.
The following `have` and explicit closer still run against the refreshed proof.

```click
spec enum Ctx { Top, Up(Ctx) }

function d(c: Ctx) -> Integer decreases c {
    match c { Ctx::Top => 0, Ctx::Up(u) => 1 + d(u) }
}

function w2(a: Ctx, b: Ctx) -> Integer { d(a) + d(b) }

theorem bound_through_wrapper(a: Ctx, b: Ctx) {
    requires 0 <= d(a) + d(b);
    ensures 0 <= w2(a, b) by {
        reveal(w2(a, b));
        rewrite(w2(a, b), d(a) + d(b));
        have 0 <= d(a) + d(b) by close();
        deduce(0 <= d(a) + d(b));
    }
}
```

```expect
pass
```
