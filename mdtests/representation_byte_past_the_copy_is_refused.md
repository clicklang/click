# A byte past the copied range is not known

`bytes::representation_byte` needs `i < n`.

```c filename=copy.c
void nothing(const unsigned char *d, const unsigned char *s, unsigned long n) {
}
```

```click
import click::bytes;

verifying "copy.c";

void nothing(const uint8 *d, const uint8 *s, uint64 n) {
    requires representation(d[0..n]) == representation(s[0..n]);
    ensures d[n] == s[n];
} by {
    apply(bytes::representation_byte(d, s, 0u64, n, n));
    step();
    close();
}
```

```expect
fail: n < n
```
