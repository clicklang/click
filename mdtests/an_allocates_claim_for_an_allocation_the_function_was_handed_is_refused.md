# A function handed an allocation cannot claim it `allocates` it

`take` returns the allocation its caller lent through `s->data`, which the caller
may hold under another name: `g(s, s->data)` returns 7. `allocates` would tell
`g` that the result differs from `held`, so `take`'s own proof refuses it.

```c filename=an_allocates_claim_for_an_allocation_the_function_was_handed_is_refused.c
struct box { int32* data; int32 n; };
int32* take(struct box* s) { int32* p = s->data; s->data = 0; return p; }
int32 g(struct box* s, int32* held) {
    int32* q = take(s);
    int32 r = 0;
    if (q == held) { r = 7; }
    free(q);
    return r;
}
```

```click
verifying "an_allocates_claim_for_an_allocation_the_function_was_handed_is_refused.c";

int32* take(struct box* s) {
    owns *s;
    consumes allocation(s->data, 4);
    consumes s->data[0..1];
    allocates(result, 4);
    produces *result;
}

int32 g(struct box* s, int32* held) {
    owns *s;
    consumes allocation(s->data, 4);
    consumes s->data[0..1];
    ensures result == 0;
}
```

```expect
fail: `allocates(result, n)` returns a pointer that is not proved to be a block this function allocated
```
