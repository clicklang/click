# An indexed read keeps its strict bounds as written obligations

```c filename=indexed_read.c
int32 get(int32* data, int32* spare, int32 len, int32 i) {
    return data[i];
}
```

```click
verifying "indexed_read.c";

int32 get(int32* data, int32* spare, int32 len, int32 i) {
    views data[0..len];
    owns spare[0..len];
    requires 0 <= i and i < len;
    ensures result == data[i];
} by {
    step() {
        requires 0 <= i and i < len by close();
    }
    close();
}
```

```expect
pass
```
