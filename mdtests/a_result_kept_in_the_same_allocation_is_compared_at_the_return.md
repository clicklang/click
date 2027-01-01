# A result kept in the same allocation is compared at the return

The callee says that its result is in the block of `b`, which is all the comparison
in the `return` needs. Nothing else has to be stated.

```c filename=t.c
int *find(int *b, int n);
int f(int *b, int n) {
    int *r = find(b, n);
    return r == b + n;
}
```

```click
verifying "t.c";

extern int32* find(int32* b, int32 n) {
    views b[0..n];
    requires 0 <= n;
    ensures same_allocation(result, b);
}

int32 f(int32* b, int32 n) {
    views b[0..n];
    requires 0 <= n;
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
