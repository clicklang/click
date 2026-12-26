# A contract cannot deny an abstract resource's separation

`box(c)` names no memory, so it is separate from `a[0..1]` for good. A contract
that denies it says that `box(c)` holds `a[0..1]`, as `contains` would, and `f`
would prove `0 == 1`.

```c filename=a.c
void put(int c, int *a);
int f(int c, int *a) { put(c, a); return 0; }
```

```click
verifying "a.c";

abstract resource box(c: int32);
extern void put(int32 c, int32* a) {
    owns box(c);
    consumes a[0..1];
    ensures not separate(box(c), memory(a[0..1]));
}
int32 f(int32 c, int32* a) {
    consumes a[0..1];
    owns box(c);
    ensures 0 == 1;
} by {
    have separate(box(c), memory(a[0..1])) by close();
    step();
    close();
}
```

```expect
fail: `box` names no memory, so it is separate from every resource held beside it
```
