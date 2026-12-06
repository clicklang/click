# A proof clause reads a field of an instance the path retired

A bare `b.tag` in a proof clause names the value `b` holds, or, once the path
has retired `b` (a call consumed it, or `unfold` opened it), the value it last
held: a retired instance's fields no longer change. Here `callee` rebinds `b`
to the instance `set` produced and unfolds it, and `caller` reads `b` after a
call consumed it. Contracts still read only held instances
(`a_postcondition_does_not_read_a_retired_instance.md`), and so do `branch
ensuring` facts (`a_branch_ensuring_does_not_read_a_retired_instance.md`).

```c filename=retired.c
void set(int *p) { *p = 1; }
void callee(int *p) { set(p); }
void caller(int *p) { set(p); }
```

```click
verifying "retired.c";
resource box(p: int32*) {
    field tag: int32;
    owns p[0..1];
}
void set(int32* p) {
    consumes b: box(p);
    produces c: box(p);
    ensures c.tag == 1;
} by {
    unfold(b);
    step();
    let c = fold(box(p), { tag: 1 });
}
void callee(int32* p) {
    consumes b: box(p);
} by {
    let { c: b } = step(set, { b: b });
    unfold(b);
    have b.tag == 1 by { close(); }
}
void caller(int32* p) {
    consumes b: box(p);
    requires b.tag == 5;
    produces c: box(p);
} by {
    let { c: c } = step(set, { b: b });
    have b.tag == 5 by { close(); }
    have c.tag == 1 by { close(); }
}
```

```expect
pass
```
