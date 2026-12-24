# An observed tag cannot choose an arithmetic domain

```click
theorem package(x: uint32) {
    requires x == 1;
    ensures tag(pack(x + 1)) == type(uint32);
}
```

```expect
fail: ambiguous arithmetic in `pack`
```
