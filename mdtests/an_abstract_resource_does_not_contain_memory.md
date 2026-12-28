# An abstract resource does not contain memory

`box(c)` names no memory, so it is separate from `a[0..1]` for good. A contract
that also puts `a[0..1]` inside it would make `a[0..1]` separate from itself,
and `f` would prove `0 == 1`.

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
    consumes a[0..1];
    ensures contains(box(c), memory(a[0..1]));
}
int32 two(int32* a, int32* b) {
    requires separate(memory(a[0..1]), memory(b[0..1]));
    ensures a != b;
}
int32 f(int32 c, int32* a) {
    consumes a[0..1];
    owns box(c);
    ensures 0 == 1;
} by {
    have separate(box(c), memory(a[0..1])) by close();
    step();
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: `box` names no memory, so it cannot contain this resource
```
