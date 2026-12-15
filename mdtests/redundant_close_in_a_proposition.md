# An explicit closer needs an open proposition

```click
theorem reflexive(x: Integer) {
    ensures x == x by {
        close();
        close();
    }
}
```

```expect
fail: `close` already closed this goal
```
