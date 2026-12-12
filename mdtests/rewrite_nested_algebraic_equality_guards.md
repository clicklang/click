# Rewrite a conditional guarded by algebraic equality

Rewriting the outer guard leaves the inner conditional available for a second
rewrite, which cites its equality with zero.

```click
spec enum Color { Red, Black }
function nested(a: Color, b: Color, c: Color, d: Color) -> int32 {
    if a == b { if c == d { 1 } else { 0 } } else { 0 }
}
theorem selected(a: Color, b: Color, c: Color, d: Color) {
    requires a == b;
    requires c != d;
    ensures nested(a, b, c, d) != 1 by {
        reveal(nested(a, b, c, d));
        rewrite(nested(a, b, c, d), if a == b { if c == d { 1 } else { 0 } } else { 0 });
        rewrite(a, b);
        have (if c == d { 1 } else { 0 }) == 0 by close();
        rewrite((if c == d { 1 } else { 0 }), 0);
        close();
    }
}
```

```expect
pass
```
