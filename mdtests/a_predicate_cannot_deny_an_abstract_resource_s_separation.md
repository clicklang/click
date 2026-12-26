# A predicate cannot deny an abstract resource's separation

The contract denies a predicate whose body is the separation `box(c)` always has
from `a[0..1]`.

```c filename=a.c
void put(int c, int *a);
int f(int c, int *a) { put(c, a); return 0; }
```

```click
verifying "a.c";

abstract resource box(c: int32);
predicate apart(c: int32, a: int32*) { separate(box(c), memory(a[0..1])) }
extern void put(int32 c, int32* a) {
    owns box(c);
    consumes a[0..1];
    ensures not apart(c, a);
}
int32 f(int32 c, int32* a) {
    consumes a[0..1];
    owns box(c);
    ensures 0 == 1;
} by {
    have separate(box(c), memory(a[0..1])) by close();
    have apart(c, a) by { reveal(apart(c, a)); close(); }
    step();
    close();
}
```

```expect
fail: `box` names no memory, so it is separate from every resource held beside it
```
