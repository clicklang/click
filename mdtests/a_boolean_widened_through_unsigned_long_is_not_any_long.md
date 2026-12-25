# A boolean widened through unsigned long is not any long

A true `_Bool` becomes 1, not every bit set.

```c filename=widen.c
long returned(_Bool c) { return (unsigned long)c; }
```

```click
verifying "widen.c";

int64 returned(bool c) {
    ensures c implies result == -1i64;
}
```

```expect
fail: unclosed goal
```
