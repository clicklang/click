# An indexed read with a computed subscript

```c filename=read_computed.c
int32 read_computed(int32* p, int32 n, int32 i) {
    return p[i + 1];
}
```

```click
verifying "read_computed.c";
int32 read_computed(int32* p, int32 n, int32 i) {
    views p[0..n];
    requires i == 0;
    requires 1 < n;
    ensures true;
} by {
    step() {
        requires defined(i + 1) by { rewrite(i, 0); close(); }
        requires 0 <= ((i + 1) as int32) and ((i + 1) as int32) < n by { rewrite(i, 0); close(); }
    }
    close();
}
```

```expect
pass
```
