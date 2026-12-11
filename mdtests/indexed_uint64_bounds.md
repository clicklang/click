# Wide indexed reads retain the bounds of the held range

```c filename=wide_access.c
int32 get(int32* data, uint64 n, uint64 i) {
    return data[i];
}
```

```click
verifying "wide_access.c";

int32 get(int32* data, uint64 n, uint64 i) {
    views data[0u64..n];
    requires i < n;
    ensures true;
} by {
    step() {
        requires 0u64 <= i and i < n by close();
    }
    close();
}
```

```expect
pass
```
