# An element read before a call is read again after it

`first` holds the element too. The goal is still about the element, which `f`
views across `bump`.

```c filename=element.c
void bump(int k);
void set(int k, int *a, int n);
int f(int k, int *a, int n, int i) {
    int first = a[i];
    bump(k);
    return a[i];
}
```

```click
verifying "element.c";
abstract resource pool(k: int32);
extern void bump(int32 k) { owns pool(k); }
extern void set(int32 k, int32* a, int32 n) { owns pool(k); owns a[0..n]; }
int32 f(int32 k, int32* a, int32 n, int32 i) {
    owns pool(k);
    views a[0..n];
    requires 0 <= i and i < n;
    ensures result == old(a[i]);
}
```

```expect
pass
```
