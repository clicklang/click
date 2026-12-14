# One theorem application can supply any conjunct

A single theorem gives three equations. The first two share a lookup key.
The third is written in reverse in the goal.

```click
function identity(x: int32) -> int32 { x }
function other(x: int32) -> int32 { x }

theorem equations(x: int32) {
    requires 0 <= x;
    ensures (identity(identity(x)) == x and identity(x) == x) and other(x) == x by {
        reveal(identity(identity(x)));
        reveal(identity(x));
        reveal(other(x));
        close();
    }
}

theorem use_equations(n: int32) {
    requires 0 <= n;
    ensures identity(n) == n by { deduce(0 <= n); }
    ensures n == other(n) by { deduce(0 <= n); }
}
```

```expect
pass
```
