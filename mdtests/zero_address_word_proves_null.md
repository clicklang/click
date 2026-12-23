# A zero address word proves a null test

```click
theorem zero_address_word(p: uint8*, n: uint64) {
    requires address(p) == n;
    requires n == 0u64;
    ensures p == 0 by { close(); }
}

theorem computed_zero_address(p: uint8*, n: uint64) {
    requires address(p) == (n - n);
    ensures p == 0 by {
        have n - n == 0u64 by { close(); }
        close();
    }
}
```

```expect
pass
```
