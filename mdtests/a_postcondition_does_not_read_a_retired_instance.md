# A postcondition does not read the proof's retired instance

A proof clause reads the last value of an instance the path retired
(`a_proof_clause_reads_a_field_of_an_instance_it_retired.md`); a contract
does not. Here `callee`'s proof rebinds `b` to the instance `set` produced,
with `tag` 1, and unfolds it, so `have b.tag == 1` holds there. The
postcondition's `b` is the instance the caller handed over, which the caller
still knows by its own pre-call `tag`; it was consumed, so `ensures b.tag == 1`
is refused rather than certified against the proof's frozen instance.

```c filename=retired.c
void set(int *p) { *p = 1; }
void callee(int *p) { set(p); }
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
    ensures b.tag == 1;
} by {
    let { c: b } = step(set, { b: b });
    unfold(b);
    have b.tag == 1 by { close(); }
}
```

```expect
fail: `b` was consumed since function entry, so this state holds no field to read
```
