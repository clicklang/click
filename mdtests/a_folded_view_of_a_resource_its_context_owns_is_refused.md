# A folded view of a resource its context owns is refused

`pair` has no fact of its own, but the `zero(q)` it views has one. `f` owns
`zero(q)`, so it could unfold it and store 7 while `pair` still promised zero.

```c filename=a_folded_view_of_a_resource_its_context_owns_is_refused.c
int get(int *p, int *q) {
    return *q;
}

int f(int *p, int *q) {
    *p = 0;
    *q = 0;
    *q = 7;
    return get(p, q);
}
```

```click
resource zero(q: int32*) {
    owns *q;
    fact *q == 0;
}

resource pair(p: int32*, q: int32*) {
    owns *p;
    views zero(q);
}

verifying "a_folded_view_of_a_resource_its_context_owns_is_refused.c";

int32 get(int32* p, int32* q) {
    consumes pair(p, q);
    ensures result == 0;
} by {
    unfold(pair(p, q));
    observe(zero(q));
    step();
    close();
}

int32 f(int32* p, int32* q) {
    consumes *p;
    owns *q;
    ensures result == 0;
} by {
    step();
    step();
    fold(zero(q));
    fold(pair(p, q));
    unfold(zero(q));
    step();
    step();
    step();
    close();
}
```

```expect
fail: body views memory
```
