# A caller cannot choose a different tag

```click
theorem forged(x: int32) {
    ensures tag(pack(x)) == type(uint32);
}
```

```expect
fail: could not establish
```
