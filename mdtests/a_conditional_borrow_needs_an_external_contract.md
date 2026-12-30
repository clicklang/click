# A conditional borrow needs an external contract

A function with a body takes a resource with a conditional body instead, as in
`mdtests/a_nullable_argument_is_a_conditional_resource.md`.

```c filename=t.c
int first(const int *p) { if (p == 0) return 0; return *p; }
```

```click
verifying "t.c";

int32 first(const int32 *p) {
    if p != 0 {
        views p[0..1];
    }
    ensures p == 0 implies result == 0;
}
```

```expect
fail: a conditional `views` clause needs an external contract
```
