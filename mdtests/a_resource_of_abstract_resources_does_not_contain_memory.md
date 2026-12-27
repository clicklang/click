# A resource of abstract resources does not contain memory

`lib(c)` holds what its body says: through `inner(c)`, only `box(c)`. That names no
memory in either case of the guard.

```c filename=a.c
void put(int c, int *a);
int two(int *a, int *b) { return 0; }
int f(int c, int *a) { put(c, a); two(a, a); return 0; }
```

```click
verifying "a.c";

abstract resource box(c: int32);
resource inner(c: int32) { if c > 0 { owns box(c); } }
resource lib(c: int32) { owns inner(c); }
extern void put(int32 c, int32* a) {
    owns lib(c);
    consumes a[0..1];
    ensures contains(lib(c), memory(a[0..1]));
}
int32 two(int32* a, int32* b) {
    requires separate(memory(a[0..1]), memory(b[0..1]));
    ensures a != b;
}
int32 f(int32 c, int32* a) {
    consumes a[0..1];
    owns lib(c);
    ensures 0 == 1;
} by {
    have separate(lib(c), memory(a[0..1])) by close();
    step();
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: `lib` names no memory, so it cannot contain this resource
```
