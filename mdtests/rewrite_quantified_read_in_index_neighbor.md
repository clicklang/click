# A neighboring byte is a different rewrite target

The premise is about the byte at the computed index. It says nothing
about the next byte.

```click
theorem neighbor(s: uint8*, i: uint64*) {
    ensures forall (j: uint64) { s[i[0] + j] == 1u8 implies s[i[0] + j + 1u64] != 2u8 } by {
        intro() { intro() {
            rewrite(s[i[0] + j], 1u8);
            close();
        } }
    }
}
```

```expect
fail: equality does not occur in the current goal
```
