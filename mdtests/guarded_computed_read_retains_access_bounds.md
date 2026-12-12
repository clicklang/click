# A guarded computed index keeps both conditions

```c filename=guarded_index.c
int32 skip_read(int32* p, int32 n, int32 i, int32 flag) {
    return flag ? p[i + 1] : 0;
}

int32 take_read(int32* p, int32 n, int32 i, int32 flag) {
    return flag ? p[i + 1] : 0;
}
```

```click
verifying "guarded_index.c";

int32 skip_read(int32* p, int32 n, int32 i, int32 flag) {
    views p[0..n];
    requires i == 2147483647;
    requires flag == 0;
    ensures result == 0;
} by {
    step() {
        requires flag != 0 implies defined(i + 1) by close();
        requires flag != 0 implies 0 <= ((i + 1) as int32) and ((i + 1) as int32) < n by close();
    }
    close();
}

int32 take_read(int32* p, int32 n, int32 i, int32 flag) {
    views p[0..n];
    requires i == 0;
    requires flag != 0;
    requires 1 < n;
    ensures true;
} by {
    step() {
        requires flag != 0 implies defined(i + 1) by close();
        requires flag != 0 implies 0 <= ((i + 1) as int32) and ((i + 1) as int32) < n by close();
    }
    close();
}
```

```expect
pass
```
