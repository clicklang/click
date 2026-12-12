# Indexed byte and wide-word reads preserve their written boundaries

```c filename=indexed_types.c
uint8 read_byte(uint8* p, int32 n, int32 i) { return p[i]; }
int64 read_wide(int64* p, int32 n, int32 i) { return p[i]; }
int32 read_constant(int32* p, int32 n, int32 flag) { return flag ? p[1] : 0; }
```

```click
verifying "indexed_types.c";
uint8 read_byte(uint8* p, int32 n, int32 i) {
    views p[0..n];
    requires 0 <= i and i < n;
    ensures result == p[i];
} by {
    step() { requires 0 <= i and i < n by close(); }
    close();
}
int64 read_wide(int64* p, int32 n, int32 i) {
    views p[0..n];
    requires 0 <= i and i < n;
    ensures result == p[i];
} by {
    step() { requires 0 <= i and i < n by close(); }
    close();
}
int32 read_constant(int32* p, int32 n, int32 flag) {
    views p[0..n];
    requires flag == 0;
    ensures result == 0;
} by {
    step() { requires flag != 0 implies 0 <= 1 and 1 < n by close(); }
    close();
}
```

```expect
pass
```
