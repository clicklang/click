# A callback that views an owned cell and produces the rest

`Fill` owns `p[0]`, takes `q[0]` unwritten and hands it back written. `copy`
views `p[0]`, which owning it allows, and produces `q[0]` as the contract
does, so its address satisfies `Fill`.

`a_callback_that_views_an_owned_cell_must_still_produce_the_rest.md` passes a
function that returns nothing at `q`.

```c filename=views_and_fills_the_rest.c
int32 copy(int32 *p, int32 *q) { q[0] = p[0]; return 0; }
int32 use(int32 (*f)(int32 *, int32 *), int32 *p, int32 *q) {
    int32 r = f(p, q);
    q[0] = 7;
    return r;
}
int32 top(int32 *p, int32 *q) { return use(&copy, p, q); }
```

```click
verifying "views_and_fills_the_rest.c";

contract int32 Fill(int32* p, int32* q) {
    owns p[0..1];
    consumes uninitialized(q[0..1]);
    produces q[0..1];
}
int32 copy(int32* p, int32* q) {
    views p[0..1];
    consumes uninitialized(q[0..1]);
    produces q[0..1];
}
int32 use(int32 (*f)(int32*, int32*), int32* p, int32* q) {
    requires Fill(f);
    owns p[0..1];
    consumes uninitialized(q[0..1]);
    produces q[0..1];
    ensures q[0] == 7;
}
int32 top(int32* p, int32* q) {
    owns p[0..1];
    consumes uninitialized(q[0..1]);
    produces q[0..1];
    ensures q[0] == 7;
}
```

```expect
pass
```
