# A local is read at a point of the body

`y` is a local of `g`. It exists only while the body runs, so a contract
clause reads it at a point of the body, `at(statement(1).exit, y)`, and
never bare. A bare local used to reach lowering at entry or exit, where it
is unbound, and stopped with "unbound variable `y`" or "internal error:
elaboration could not type this C value". It is now a type error that
says where to read it; the first clause, read at a point, is accepted.

```c filename=g.c
unsigned g(unsigned x) {
    unsigned y = x;
    return y;
}
```

```click
verifying "g.c";
uint32 g(uint32 x) {
    ensures at(statement(0).exit, y) == x;
    ensures y == x;
}
```

```expect
fail: `y` is a local of `g`, which exists only while its body runs
```
