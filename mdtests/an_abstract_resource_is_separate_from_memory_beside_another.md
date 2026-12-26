# An abstract resource is separate from memory beside another

A `box(0)` written beside the memory does not make `box(c)` overlap either: `f`
holds all three side by side.

```c filename=a.c
void put(int c, int *a);
int f(int c, int *a) { put(c, a); return 0; }
```

```click
verifying "a.c";

abstract resource box(c: int32);
resource lib(c: int32) { owns box(c); }
extern void put(int32 c, int32* a) {
    owns box(c);
    owns a[0..1];
    owns box(0);
    ensures not separate(box(c), memory(a[0..1]) * box(0));
}
int32 f(int32 c, int32* a) {
    owns box(c);
    owns a[0..1];
    owns box(0);
    ensures 0 == 1;
} by {
    have separate(box(c), memory(a[0..1]) * box(0)) by close();
    step();
    close();
}
```

```expect
fail: `box` names no memory, so it is separate from every resource held beside it
```
