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

int32* subtract_offset(int32* data, int32 len, int32 i) {
    return data - i;
}

int32* displaced(int32* p, int32 n, int32 first, int32 next) {
    int32* cursor = p + first;
    return cursor + next;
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

int32* subtract_offset(int32* data, int32 len, int32 i) {
    views data[0..len];
    requires i == -1;
    requires 1 <= len;
    ensures result == data - i;
} by {
    step() {
        requires 0 <= ((0 - i) as int32) and ((0 - i) as int32) <= len by { rewrite(i, -1); close(); }
    }
    close();
}

int32* displaced(int32* p, int32 n, int32 first, int32 next) {
    views p[0..n];
    requires first == 1;
    requires next == 1;
    requires 2 <= n;
    ensures true;
} by {
    step();
    step() {
        requires 0 <= first and first <= n by { rewrite(first, 1); close(); }
    }
    step() {
        requires defined(first + next) by { rewrite(first, 1); rewrite(next, 1); close(); }
        requires 0 <= ((first + next) as int32) and ((first + next) as int32) <= n by {
            rewrite(first, 1);
            rewrite(next, 1);
            close();
        }
    }
    close();
}
```

```expect
pass
```
