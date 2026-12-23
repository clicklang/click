# A callback that views an owned cell must still produce the rest

`Acquire` owns `p[0]` and hands the caller `q[0]`. `peek` only views `p[0]`,
which owning it allows, but `peek` returns nothing at `q`. Its address does
not satisfy `Acquire`: `use` would otherwise store to a cell `top` never
held, and `client` returns 7, not 2.

`a_callback_that_views_an_owned_cell_and_produces_the_rest.md` passes a
function that does hand over `q[0]`.

```c filename=views_and_produces_nothing.c
int32 peek(int32 *p, int32 *q) { return p[0]; }
int32 use(int32 (*f)(int32 *, int32 *), int32 *p, int32 *q) {
    int32 r = f(p, q);
    q[0] = 7;
    return r;
}
int32 top(int32 *p, int32 *q) { return use(&peek, p, q); }
int32 client(void) {
    int32 a = 1;
    int32 b = 2;
    top(&a, &b);
    return b;
}
```

```click
verifying "views_and_produces_nothing.c";

contract int32 Acquire(int32* p, int32* q) {
    owns p[0..1];
    produces q[0..1];
}
int32 peek(int32* p, int32* q) {
    views p[0..1];
}
int32 use(int32 (*f)(int32*, int32*), int32* p, int32* q) {
    requires Acquire(f);
    owns p[0..1];
    produces q[0..1];
}
int32 top(int32* p, int32* q) {
    owns p[0..1];
}
int32 client() {
    ensures result == 2;
}
```

```expect
fail contains function `peek` does not satisfy named contract `Acquire` automatically
```
