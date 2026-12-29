# A pointer rewrite passes over an unrelated algebraic equation

The left alternative contains no pointer to replace. Rewriting the
application in the right alternative leaves a reflexive equality.

```click
spec enum Flag { On, Off, }

function id(p: int32*) -> int32* { p }

theorem alternatives(p: int32*, q: int32*, f: Flag) {
    requires id(p) == q;
    ensures f == Flag::On or id(p) == q by {
        rewrite(id(p), q);
        close();
    }
}
```

```expect
pass
```
