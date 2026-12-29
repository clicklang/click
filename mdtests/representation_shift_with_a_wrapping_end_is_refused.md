# A shifted snapshot needs an exact end

`k + n` is the end of a byte range, so it must not wrap.

```c filename=empty.c
void nothing(void) {
}
```

```click
import click::bytes;

theorem shifted(a: uint8[], k: uint64, n: uint64) {
    ensures representation(a + k, 0u64, n) == representation(a, k, k + n) by {
        apply(bytes::representation_shift(a, k, n));
        close();
    }
}
```

```expect
fail: k <= to_integer(k + n)
```
