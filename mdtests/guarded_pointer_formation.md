# Both paths retain a conditional pointer formation condition

```c filename=conditional_address.c
int32* skipped_endpoint(int32* p, int32 n, int32 i, int32 flag) {
    return flag ? p + i : p;
}

int32* selected_endpoint(int32* p, int32 n, int32 i, int32 flag) {
    return flag ? p + i : p;
}
```

```click
verifying "conditional_address.c";

int32* skipped_endpoint(int32* p, int32 n, int32 i, int32 flag) {
    views p[0..n];
    requires flag == 0;
    requires i < 0;
    ensures result == p;
} by {
    step() {
        requires flag != 0 implies 0 <= i and i <= n by close();
    }
    close();
}

int32* selected_endpoint(int32* p, int32 n, int32 i, int32 flag) {
    views p[0..n];
    requires flag != 0;
    requires i == n;
    ensures result == p + i;
} by {
    step() {
        requires flag != 0 implies 0 <= i and i <= n by close();
    }
    close();
}
```

```expect
pass
```
