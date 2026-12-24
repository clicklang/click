# A uint64 step back past int64 is refused

No object is that large. The count would otherwise convert to -1 and step
forward by one.

```click
theorem forward(p: int32*, i: uint64) {
    requires i == 18446744073709551615u64;
    ensures p - i == p + 1;
}
```

```expect
fail: denotes a value only where
```
