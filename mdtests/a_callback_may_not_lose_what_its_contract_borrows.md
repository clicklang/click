# A callback may not lose what its contract borrows

`Keep` borrows both cells, so `use` still counts on what it wrote there. `drop`
returns them as `uninitialized(...)`, which takes that away.

```c filename=callback.c
void drop(int32 *p) { return; }
int32 use(void (*f)(int32 *)) { int32 x[2]; x[0] = 1; x[1] = 1; f(x); return x[1]; }
int32 top(void) { return use(&drop); }
```

```click
verifying "callback.c";

contract void Keep(int32* p) {
    owns uninitialized(p[0..2]);
}
void drop(int32* p) {
    consumes uninitialized(p[0..2]);
    produces uninitialized(p[0..1]);
    produces uninitialized(p[1..2]);
}
int32 use(void (*f)(int32*)) {
    requires Keep(f);
    ensures result == result;
}
int32 top() {
    ensures result == result;
}
```

```expect
fail: function `drop` does not satisfy named contract `Keep` automatically
```
