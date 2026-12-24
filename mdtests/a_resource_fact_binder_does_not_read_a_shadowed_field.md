# A resource fact's binder does not read a shadowed field

The bound `v` is 1, so the last fact is false and no `cell` can be built.
`set` verified while a bare name in a resource body read the field of its
name before any nearer binder: the fact was then `7 == 7`.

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
    fact (let v: int32 = 1; v) == 7;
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
fail: fact 2 of 2 of the resource body is not established
```
