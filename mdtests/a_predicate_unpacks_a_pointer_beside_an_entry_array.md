# A predicate that unpacks a pointer reads it where the predicate is applied

`q` is applied after the store, so the pointer in the `Box` is read there,
beside the entry array.

```c filename=p.c
void f(int *p) { p[0] = 2; }
```

```click
verifying "p.c";

spec enum Box { Empty, Full(int32*) }

predicate q(a: int32*, d: Box) {
    a[0] == 1 and (match d { Box::Empty => 2, Box::Full(c) => c[0] }) == 2
}

void f(int32* p) {
    owns p[0..1];
    requires p[0] == 1;
    ensures q(old(p), Box::Full(p));
} by {
    step();
    step();
    have q(old(p), Box::Full(p)) by { reveal(q(old(p), Box::Full(p))); close(); }
    close();
}
```

```expect
pass
```
