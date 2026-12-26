# A call given abstract owners keeps a cell of a range the caller holds

The calls may change what their owners hold, never the `p[0..n]` the caller
keeps, at any index in the range.

```c filename=t.c
void use(int k);
void use2(int k, int j);

int stored(int *p, int n, int i) {
    p[i] = 3;
    use(1);
    return p[i];
}

int two(int *p, int n, int i) {
    use2(1, 2);
    return p[i];
}

int viewed(const int *p, int n, int i) {
    use(1);
    return p[i];
}

int thrice(int *p, int n, int i) {
    use(1);
    use(1);
    use(1);
    return p[i];
}

int four(int *p, int i) {
    use(1);
    return p[i];
}

long wide(long *p, int n, int i) {
    use(1);
    return p[i];
}
```

```click
verifying "t.c";

abstract resource tok(k: int32);

extern void use(int32 k) {
    owns tok(k);
}

extern void use2(int32 k, int32 j) {
    owns tok(k);
    owns tok(j);
}

int32 stored(int32* p, int32 n, int32 i) {
    owns tok(1);
    owns p[0..n];
    requires 0 <= i and i < n;
    ensures result == 3;
}

int32 two(int32* p, int32 n, int32 i) {
    owns tok(1);
    owns tok(2);
    owns p[0..n];
    requires 0 <= i and i < n;
    ensures result == old(p[i]);
}

int32 viewed(const int32* p, int32 n, int32 i) {
    owns tok(1);
    views p[0..n];
    requires 0 <= i and i < n;
    ensures result == p[i];
}

int32 thrice(int32* p, int32 n, int32 i) {
    owns tok(1);
    owns p[0..n];
    requires 0 <= i and i < n;
    ensures result == old(p[i]);
}

int32 four(int32* p, int32 i) {
    owns tok(1);
    owns p[0..4];
    requires 0 <= i and i < 4;
    ensures result == old(p[i]);
}

int64 wide(int64* p, int32 n, int32 i) {
    owns tok(1);
    owns p[0..n];
    requires 0 <= i and i < n;
    ensures result == old(p[i]);
}
```

```expect
pass
```
