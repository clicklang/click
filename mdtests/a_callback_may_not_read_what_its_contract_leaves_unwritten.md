# A callback may not read what its contract leaves unwritten

`Reader` hands over `p[0]` unwritten, so `use` may pass a fresh local. `get`
reads the cell, so it does not satisfy `Reader`.

```c filename=callback.c
int32 get(int32 *p) { return p[0]; }
int32 use(int32 (*f)(int32 *)) { int32 x; return f(&x); }
int32 top(void) { return use(&get); }
```

```click
verifying "callback.c";

contract int32 Reader(int32* p) {
    owns uninitialized(p[0..1]);
}
int32 get(int32* p) {
    owns p[0..1];
}
int32 use(int32 (*f)(int32*)) {
    requires Reader(f);
    ensures result == result;
}
int32 top() {
    ensures result == result;
}
```

```expect
fail: function `get` does not satisfy named contract `Reader` automatically
```
