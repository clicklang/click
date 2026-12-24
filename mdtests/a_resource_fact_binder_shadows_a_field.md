# A resource fact's binder shadows a field

A `let`, match arm, lambda or range binder in a resource body binds its
name's uses, even where the resource has a field of the same name. After the
binder's body the name is the field again.
`a_resource_fact_binder_does_not_read_a_shadowed_field.md` is the refused
counterpart.

```c filename=set.c
void set(int *p) {
    p[0] = 7;
}
```

```click
spec enum Pair {
    Empty,
    Both(int32, int32),
}

resource cell(p: int32*) {
    field v: int32;
    owns p[0..1];
    fact p[0] == v;
    fact (let v: int32 = 1; v) == 1;
    fact (match Pair::Both(1, 2) { Pair::Empty => 0, Pair::Both(v, w) => v, }) == 1;
    fact (|v: int32| -> int32 { v })(1) == 1;
    fact (0..3).all(|v| { v < 3 });
    fact v == 7;
}

verifying "set.c";

void set(int32* p) {
    consumes p[0..1];
    produces made: cell(p);
} by {
    step();
    let made = fold(cell(p), { v: 7 });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
