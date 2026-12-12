# Pointer-coordinate arithmetic does not add a separate signed arithmetic obligation

```c filename=distance.c
long distance_plus_one(int32 *left, int32 *right) { return (right - left) + 1; }
```

```click
verifying "distance.c";

int64 distance_plus_one(int32* left, int32* right) {
    requires same_allocation(right, left);
    requires defined((right - left) + 1i64);
    ensures result == (right - left) + 1i64;
} by {
    step() {
        requires same_allocation(right, left) by close();
        requires defined((right - left) + 1i64) by close();
    }
    close();
}
```

```expect
pass
```
