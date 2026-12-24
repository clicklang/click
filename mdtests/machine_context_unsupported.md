# A machine context refuses unsupported signed 128-bit arithmetic

```click
theorem invalid() {
    ensures type_of((1 + 2 : int128)) == type(int128);
}
```

```expect
fail: arithmetic at `int128` is not supported
```
