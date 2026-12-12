# `unfold` rewrites each occurrence of the exact call

`reveal(f(n))` adds the defining equation of `f(n)` and replaces every
occurrence of the call `f(n)` in the goal by one layer of its body. A call of
the same function at another argument, `f(m)`, stays folded, and so does the
recursive call in the body of `steps`. The refreshed goal is lowered again,
retaining the constant order guard of `steps(2)`. The closer selects its false
arm using the explicit `steps(1) == 0` premise. The last theorem writes
`close()` to discharge the goal after `unfold` reduces it to a true equality.

```click
function f(x: int32) -> int32 { x }

function steps(n: int32) -> int32
    decreases n
{
    if n <= 0 { 0 } else { steps(n - 1) }
}

theorem every_occurrence(n: int32, m: int32) {
    requires f(m) == m;
    ensures f(n) + f(n) == n + n implies f(m) == m by {
        reveal(f(n));
        intro() {
            close();
        }
    }
}

theorem one_layer() {
    requires steps(1) == 0;
    ensures steps(2) == 0 by {
        reveal(steps(2));
        rewrite(steps(2), if 2 <= 0 { 0 } else { steps(2 - 1) });
        deduce(steps(1) == 0);
    }
}

theorem refreshed_to_true() {
    ensures f(3) == 3 by {
        reveal(f(3));
        close();
    }
}
```

```expect
pass
```
