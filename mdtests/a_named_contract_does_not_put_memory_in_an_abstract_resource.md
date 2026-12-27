# A named contract does not put memory in an abstract resource

The contract of a callback is refused as an `extern` one is, and so is one that
says it through a predicate.

```c filename=a.c
int two(int *a, int *b) { return 0; }
int f(int c, int *a, void (*cb)(int, int *)) { cb(c, a); two(a, a); return 0; }
```

```click
verifying "a.c";

abstract resource box(c: int32);
predicate inside(c: int32, a: int32*) { contains(box(c), memory(a[0..1])) }
contract void Put(int32 c, int32* a) {
    owns box(c);
    consumes a[0..1];
    ensures inside(c, a);
}
int32 two(int32* a, int32* b) {
    requires separate(memory(a[0..1]), memory(b[0..1]));
    ensures a != b;
}
int32 f(int32 c, int32* a, void (*cb)(int32, int32*)) {
    requires Put(cb);
    consumes a[0..1];
    owns box(c);
    ensures 0 == 1;
} by {
    have separate(box(c), memory(a[0..1])) by close();
    step();
    reveal(inside(c, a));
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: `box` names no memory, so it cannot contain this resource
```
