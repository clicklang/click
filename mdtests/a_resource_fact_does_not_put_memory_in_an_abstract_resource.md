# A resource fact does not put memory in an abstract resource

The two facts are about `lib(c)` in one memory, which `mv` does not change. `lib`
is known to name no memory while the bodies are still being read.

```c filename=a.c
void mv(int c, int *a);
int two(int *a, int *b) { return 0; }
int f(int c, int *a) { mv(c, a); two(a, a); return 0; }
```

```click
verifying "a.c";

abstract resource box(c: int32);
resource lib(c: int32) { owns box(c); }
resource apart(c: int32, a: int32*) {
    owns lib(c);
    fact separate(lib(c), memory(a[0..1]));
}
resource hold(c: int32, a: int32*) {
    owns lib(c);
    fact contains(lib(c), memory(a[0..1]));
}
extern void mv(int32 c, int32* a) {
    consumes apart(c, a);
    produces hold(c, a);
}
int32 two(int32* a, int32* b) {
    requires separate(memory(a[0..1]), memory(b[0..1]));
    ensures a != b;
}
int32 f(int32 c, int32* a) {
    consumes apart(c, a);
    produces hold(c, a);
    ensures 0 == 1;
} by {
    observe(apart(c, a));
    step();
    observe(hold(c, a));
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: `lib` names no memory, so it cannot contain this resource
```
