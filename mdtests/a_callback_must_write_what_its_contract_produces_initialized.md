# A callback must write what its contract produces as initialized

`use` reads the cell `Init` promises to initialize. `init` writes nothing and
says so, so it does not satisfy `Init`.

```c filename=callback.c
void init(int32 *p) { return; }
int32 use(void (*f)(int32 *)) { int32 x; f(&x); return x; }
int32 top(void) { return use(&init); }
```

```click
verifying "callback.c";

contract void Init(int32* p) {
    consumes uninitialized(p[0..1]);
    produces p[0..1];
}
void init(int32* p) {
    owns uninitialized(p[0..1]);
}
int32 use(void (*f)(int32*)) {
    requires Init(f);
    ensures result == result;
}
int32 top() {
    ensures result == result;
}
```

```expect
fail: function `init` does not satisfy named contract `Init` automatically
```
