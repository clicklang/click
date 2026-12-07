# Reveal exposes a defining equality for an explicit rewrite

```click
function doubled(x: Integer) -> Integer {
    x + x
}

theorem reveal_then_rewrite(x: Integer) {
    ensures doubled(x) == x + x by {
        reveal(doubled(x));
        rewrite(doubled(x), x + x);
        close();
    }
}
```

```expect
pass
```
