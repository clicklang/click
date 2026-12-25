# A callback may not return a written cell unwritten

`Keep` returns the cell initialized, and `use` reads it after the call. `drop`
returns it as `uninitialized(...)`, so it does not satisfy `Keep`.

```c filename=callback.c
void drop(int32 *p) { return; }
int32 use(void (*f)(int32 *)) { int32 x; x = 1; f(&x); return x; }
int32 top(void) { return use(&drop); }
```

```click
verifying "callback.c";

contract void Keep(int32* p) {
    owns p[0..1];
}
void drop(int32* p) {
    consumes p[0..1];
    produces uninitialized(p[0..1]);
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
