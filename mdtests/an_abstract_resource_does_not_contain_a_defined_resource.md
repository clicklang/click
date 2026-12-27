# An abstract resource does not contain a defined resource

`cell(a)` owns `a[0..1]`, which `box(c)` cannot hold.

```c filename=a.c
void put(int c, int *a);
int two(int *a, int *b) { return 0; }
int f(int c, int *a) { put(c, a); two(a, a); return 0; }
```

```click
verifying "a.c";

abstract resource box(c: int32);
resource cell(p: int32*) { owns p[0..1]; }
extern void put(int32 c, int32* a) {
    owns box(c);
    consumes cell(a);
    ensures contains(box(c), cell(a));
}
int32 two(int32* a, int32* b) {
    requires separate(memory(a[0..1]), memory(b[0..1]));
    ensures a != b;
}
int32 f(int32 c, int32* a) {
    requires contains(cell(a), memory(a[0..1]));
    requires separate(box(c), memory(a[0..1]));
    consumes cell(a);
    owns box(c);
    ensures 0 == 1;
}
```

```expect
fail: `box` names no memory, so it cannot contain this resource
```
