# A typed let must fit even at int8

```click
theorem bad<T: intn>() {
    let n: T = -129;
    ensures n == n;
}
```

```expect
fail: at every signed width
```
