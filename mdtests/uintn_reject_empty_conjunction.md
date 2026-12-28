# Every unsigned word equals its conjunction with itself

```click
theorem no_value_is_its_own_conjunction() {
    ensures (exists (x: uint128) { (x & x) == x }) implies false by {
        intro() {
            let w = obtain(exists (x: uint128) { (x & x) == x });
            close();
        }
    }
}
```

```expect
fail: could not establish `false`
```
