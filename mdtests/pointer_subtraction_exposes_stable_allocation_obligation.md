# Pointer subtraction retains the allocation obligation in an explicit step

```c filename=distance.c
long distance(int32 *left, int32 *right) { return right - left; }
```

```click
verifying "distance.c";

int64 distance(int32* left, int32* right) {
    requires same_allocation(right, left);
    ensures result == right - left;
} by {
    step() {
        requires same_allocation(right, left) by close();
    }
    close();
}
```

```expect
pass
```
