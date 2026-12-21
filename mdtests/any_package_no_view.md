# Recovering a pointer conveys no memory permission

```click
theorem invalid(a: any) {
    ensures 0 == 0 by {
        match a {
            pack<int32*>(p) => { have defined(p[0]); close(); }
            _ => { close(); }
        }
    }
}
```

```expect
fail: could not establish `defined(p[0])`
```
