# `at` reads the last value of an instance retired before the point

A call that consumes a resource instance retires it: the current state no
longer holds it, and its fields no longer change. `at(point, name.field)` at a
point after the call reads the value the instance last held
(`at_a_point_before_an_instance_exists_names_where_it_is_introduced.md` is
the refusal for a point before it exists).

```c filename=retired.c
void touch(int *p) {}
void caller(int *p) { touch(p); }
```

```click
verifying "retired.c";
resource box(p: int32*) {
    field tag: int32;
    owns p[0..1];
}
void touch(int32* p) {
    consumes b: box(p);
    produces c: box(p);
    ensures c.tag == 0;
} by {
    unfold(b);
    let c = fold(box(p), { tag: 0 });
}
void caller(int32* p) {
    consumes b: box(p);
    requires b.tag == 5;
    produces c: box(p);
} by {
    let { c: c } = step(touch, { b: b });
    have at(call(touch, 0).exit, b.tag) == 5 by { close(); }
    have at(call(touch, 0).exit, c.tag) == 0 by { close(); }
}
```

```expect
pass
```
