# Fold resolves pure functions in resource arguments

The proof uses the same function in a proposition and in the argument of
a named resource. The equality proved before the fold discharges its body fact.

```c filename=pack.c
void pack(int *p, int x) {}
```

```click
verifying "pack.c";

function identity(x: int32) -> int32 { x }

resource token(n: int32) {
    field value: int32;
    fact value == n;
}

// A fieldless fold uses the ordinary resource exchange. The result's
// logical tag must match the promised tag x.
resource mark(p: int32*, n: int32) {
    owns p[0..1];
}

void pack(int32 *p, int32 x) {
    consumes p[0..1];
    produces mark(p, x);
    produces t: token(x);
    ensures t.value == x;
} by {
    reveal(identity(x));
    have identity(x) == x;
    let t = fold(token(identity(x)), { value: x });
    fold(mark(p, identity(x)));
    step();
}
```

```expect
pass
```
