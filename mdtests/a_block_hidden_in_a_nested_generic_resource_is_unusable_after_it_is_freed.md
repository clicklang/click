# A block hidden in a nested generic resource is unusable after it is freed

The block's owner is reached through two resources with type arguments.

```c filename=t.c
void ec(int *x);
int f(int *x) {
    int c = 0;
    ec(x);
    c = x == 0;
    return c;
}
```

```click
verifying "t.c";

abstract resource ticket<A>();
resource block<T: Copy>(y: int32*) {
    let q: int32* where q == y;
    owns allocation(q, 4);
    owns q[0..1];
    owns ticket<Option<T>>();
}
resource outer<T: Copy>(x: int32*) {
    owns block<T>(x);
}

extern void ec(int32* x) {
    consumes outer<int32>(x);
}

int32 f(int32* x) {
    consumes outer<int32>(x);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
