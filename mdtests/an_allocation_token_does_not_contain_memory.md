# An allocation token does not contain memory

`allocation(p, 4)` is the right to free `p`. The memory is owned beside it, as
`p[0..1]`, and is not inside it.

```c filename=a.c
void put(int *p, int *a);
int two(int *a, int *b) { return 0; }
int f(int *p, int *a) { put(p, a); two(a, a); return 0; }
```

```click
verifying "a.c";

extern void put(int32* p, int32* a) {
    owns allocation(p, 4);
    consumes a[0..1];
    ensures contains(allocation(p, 4), memory(a[0..1]));
}
int32 two(int32* a, int32* b) {
    requires separate(memory(a[0..1]), memory(b[0..1]));
    ensures a != b;
}
int32 f(int32* p, int32* a) {
    requires separate(allocation(p, 4), memory(a[0..1]));
    consumes a[0..1];
    owns allocation(p, 4);
    ensures 0 == 1;
}
```

```expect
fail: `allocation` names no memory, so it cannot contain this resource
```
