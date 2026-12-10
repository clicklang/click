# Written pointer formation exposes the one-past bound

```c filename=offset.c
int32* endpoint(int32* data, int32 len, int32 i) {
    return data + i;
}
int32* indexed_endpoint(int32* data, int32 len, int32 i) {
    return &data[i];
}

int32* wide_endpoint(int32* data, uint64 len, uint64 i) {
    return data + i;
}

int32 local_endpoint(int32 i) {
    int32 a[2];
    int32* p = &a[i];
    return p == &a[0];
}
```

```click
verifying "offset.c";

int32* endpoint(int32* data, int32 len, int32 i) {
    views data[0..len];
    requires 0 <= i and i <= len;
    ensures result == data + i;
} by {
    step() {
        requires 0 <= i and i <= len by close();
    }
    close();
}
int32* indexed_endpoint(int32* data, int32 len, int32 i) {
    views data[0..len];
    requires i == len;
    requires 0 <= len;
    ensures result == data + i;
} by {
    step() {
        requires 0 <= i and i <= len by close();
    }
    close();
}

int32* wide_endpoint(int32* data, uint64 len, uint64 i) {
    views data[0u64..len];
    requires 0u64 <= i and i <= len;
    ensures result == data + i;
} by {
    step() {
        requires 0u64 <= i and i <= len by close();
    }
    close();
}

int32 local_endpoint(int32 i) {
    requires i == 2;
    ensures result == 0;
} by {
    step();
    step();
    step() {
        requires 0 <= i and i <= 2 by { rewrite(i, 2); close(); }
    }
    step();
    close();
}
```

```expect
pass
```
