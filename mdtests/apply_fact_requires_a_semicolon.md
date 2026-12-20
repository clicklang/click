# An implication application ends with a semicolon

```click
theorem test(x: int32, y: int32) {
    requires x > 0;
    requires x > 0 implies y > 0;
    ensures y > 0 by {
        have h: x > 0 implies y > 0 by close();
        apply(h)
        close();
    }
}
```

```expect
fail: expected `;`, got identifier `close`
```
