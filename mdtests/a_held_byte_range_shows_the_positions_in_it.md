# A held byte range shows the positions in it

The size of `y`'s object is not known. The bytes held through the view, or
the elements held through `y`, show each byte position up to their end.

```c filename=run.c
int bytes(int *y, int i, int j) {
    return 0;
}

int elements(int *y, unsigned long n, unsigned long j) {
    return 0;
}

int counted_by_long(int *y, long n, long j) {
    return 0;
}

int end(int *y, unsigned long n, unsigned long j) {
    return 0;
}
```

```click
verifying "run.c";

int32 bytes(int32* y, int32 i, int32 j) {
    views (y as (uint8*))[0..i];
    requires 1 <= i and 0 <= j and j <= i;
    ensures defined((y as (uint8*)) + j);
}

int32 elements(int32* y, uint64 n, uint64 j) {
    views y[0..n];
    requires n <= 100 and j <= n * 4;
    ensures defined((y as (uint8*)) + j);
}

int32 counted_by_long(int32* y, int64 n, int64 j) {
    views y[0..n];
    requires 0 <= n and n <= 100 and 0 <= j and j < n * 4;
    ensures defined((y as (uint8*)) + j);
}

int32 end(int32* y, uint64 n, uint64 j) {
    views y[0..n];
    requires n <= 100 and j == n * 4;
    ensures defined((y as (uint8*)) + j);
}
```

```expect
pass
```
