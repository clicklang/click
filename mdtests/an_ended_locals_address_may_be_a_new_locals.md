# An ended local's address may be a new local's

`p` may point to a local of a function that has returned, whose storage `y` can
take. Nothing shows that `p` is live, so `p == &y` is refused.

```c filename=an_ended_locals_address_may_be_a_new_locals.c
int same(int *p) {
    int y = 2;
    return p == &y;
}
```

```click
verifying "an_ended_locals_address_may_be_a_new_locals.c";

int32 same(int32* p) {
    ensures result == 0;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
