# An observed comparison spells a literal as an Integer

After rewriting the pointer, the raised comparison should retain the
observation on the byte conversion and spell the other operand as `0`.

```click
theorem c(p: const uint8*, bytes: uint8[], n: uint64) {
    requires p == bytes + n;
    ensures to_integer(p[0] as int32) == 0 by {
        rewrite(p, bytes + n);
        close();
    }
}
```

```expect
fail: could not establish `to_integer((bytes[n] as int32)) == 0`
```
