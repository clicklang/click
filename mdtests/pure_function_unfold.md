# Revealing a pure function and rewriting with its definition

`reveal` supplies the defining equation. The explicit `rewrite` substitutes
that equation into the goal before `deduce` uses the bound on `n`.

```click quick-solve
function clamp_nonpositive(n: int32) -> int32 {
    if n <= 0 { 0 } else { n }
}

theorem clamp_nonpositive_is_zero(n: int32) {
    requires n <= 0;
    ensures clamp_nonpositive(n) == 0 by {
        reveal(clamp_nonpositive(n));
        rewrite(clamp_nonpositive(n), if n <= 0 { 0 } else { n });
        deduce(n <= 0);
    }
}
```

```expect
pass
```
