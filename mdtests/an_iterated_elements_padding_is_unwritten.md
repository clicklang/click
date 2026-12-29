# An element taken out of iterated ownership has unwritten padding

`pool` owns whole records, whose padding nobody promised to write.

```c filename=padding.c
struct record { char c; int x; };

int f(struct record *s, int *busy, int n) {
    if (busy[0] != 0)
        return 0;
    return ((const unsigned char *)(const void *)s)[1];
}
```

```click
resource pool(s: struct record*, busy: int32*, n: int32) {
    owns busy[0..n];
    forall (k: int32) where 0 <= k and k < n {
        if busy[k] == 0 {
            owns s[k..k + 1];
        }
    }
}

verifying "padding.c";
int32 f(struct record* s, int32* busy, int32 n) {
    requires 0 < n;
    requires n < 100;
    owns pool(s, busy, n);
    ensures result == result;
} by {
    unfold(pool(s, busy, n));
    if busy[0] != 0 {
        step_until(function.exit);
        fold(pool(s, busy, n));
        close();
    } else {
        unfold(pool(s, busy, n)[0]);
        step_until(function.exit);
        fold(pool(s, busy, n)[0]);
        fold(pool(s, busy, n));
        close();
    }
}
```

```expect
fail: read of uninitialized storage
```
