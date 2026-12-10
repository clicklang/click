# An indexed read keeps its strict bounds as written obligations

```c filename=indexed_read.c
int32 get(int32* data, int32* spare, int32 len, int32 i) {
    return data[i];
}
int32 skipped(int32* data, int32 len, int32 i, int32 flag) {
    return flag ? data[i] : 0;
}
int32 selected(int32* data, int32 len, int32 i, int32 flag) {
    return flag ? data[i] : 0;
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
int32 skipped(int32* data, int32 len, int32 i, int32 flag) {
    owns data[0..len];
    requires i < 0;
    requires flag == 0;
    ensures result == 0;
} by {
    step() {
        requires flag != 0 implies 0 <= i and i < len by close();
    }
    close();
}

int32 selected(int32* data, int32 len, int32 i, int32 flag) {
    owns data[0..len];
    requires 0 <= i and i < len;
    requires flag != 0;
    ensures result == data[i];
} by {
    step() {
        requires flag != 0 implies 0 <= i and i < len by close();
    }
    close();
}
```

```expect
pass
```
