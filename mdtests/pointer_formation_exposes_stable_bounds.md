# Written pointer formation exposes the one-past bound

```c filename=offset.c
int32* endpoint(int32* data, int32 len, int32 i) {
    return data + i;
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
```

```expect
pass
```
