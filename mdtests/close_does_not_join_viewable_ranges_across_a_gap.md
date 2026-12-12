# `close()` does not join viewable ranges across a gap

`p[2]` is in neither viewable range, so `p[0..4]` is not viewable.

```click
theorem gap(p: int32[]) {
    requires viewable(p[0..2]);
    requires viewable(p[3..4]);
    ensures viewable(p[0..4]) by { close(); }
}
```

```expect
fail: no checked source proof was constructed for `viewable(p[0..4])`
```
