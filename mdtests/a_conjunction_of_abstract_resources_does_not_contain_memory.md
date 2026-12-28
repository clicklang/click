# A conjunction of abstract resources does not contain memory

Neither `box(c)` nor `box(0)` names memory, so the two together name none.

```c filename=a.c
void put(int c, int *a);
int two(int *a, int *b) { return 0; }
int f(int c, int *a) { put(c, a); two(a, a); return 0; }
```

```click
verifying "a.c";

abstract resource box(c: int32);
extern void put(int32 c, int32* a) {
    owns box(c);
    owns box(0);
    consumes a[0..1];
    ensures contains(box(c) * box(0), memory(a[0..1]));
}
int32 two(int32* a, int32* b) {
    requires separate(memory(a[0..1]), memory(b[0..1]));
    ensures a != b;
}
int32 f(int32 c, int32* a) {
    requires separate(box(c) * box(0), memory(a[0..1]));
    consumes a[0..1];
    owns box(c);
    owns box(0);
    ensures 0 == 1;
}
```

```expect
fail: `box` names no memory, so it cannot contain this resource
```
