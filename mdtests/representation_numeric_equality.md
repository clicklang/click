# Equal numeric bytes cannot prove equal representations

```click
import click::bytes;

theorem distinguish(a: uint8[], b: uint8[], n: uint64) {
    requires bytes::equal(a, 0u64, b, 0u64, n);
    ensures representation(a[0..n]) == representation(b[0..n]);
}
```

```expect
fail: could not establish `representation(a, 0, n) == representation(b, 0, n)`
```
