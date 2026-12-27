# Observed fields cannot determine an associated resource type

Two instances of this wrapper can hold different pointers. The type of
the parent alone cannot determine the address of its child.

```c filename=type_of_observed_child.c
struct cursor { int *at; };
void unpack(struct cursor *s) {}
```

```click
verifying "type_of_observed_child.c";

resource cell(p: int32*) {
    field v: int32;
    owns *p;
    fact *p == v;
}
resource cursor(s: struct cursor*) {
    field current: int32*;
    owns s->at;
    fact s->at == current;
    owns element: cell(current);
}
void unpack(struct cursor *s) {
    consumes wrapped: cursor(s);
    produces item: type_of(wrapped.element);
}
```

```expect
fail: resource input `wrapped` has no fixed associated type `element`
```
