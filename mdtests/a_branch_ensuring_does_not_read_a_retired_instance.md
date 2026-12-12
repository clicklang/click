# A `branch ensuring` fact does not read a retired instance

A proof clause reads the last value of an instance the path retired
(`a_proof_clause_reads_a_field_of_an_instance_it_retired.md`), so each arm's
`have b.tag == 5` holds after the call consumed `b`. A `branch ensuring` fact
is an interface checked against each arm and the joined state, and reads only
held instances, so `fact b.tag == 5` is refused.

```c filename=retired.c
void touch(int *p) {}
void both(int *p, int k) { if (k) { touch(p); } else { touch(p); } }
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
void both(int32* p, int32 k) {
    consumes b: box(p);
    requires b.tag == 5;
    produces c: box(p);
} by {
    branch ensuring { fact b.tag == 5; } {
        true => {
            let { c: c } = step(touch, { b: b });
            have b.tag == 5 by { close(); }
        }
        false => {
            let { c: c } = step(touch, { b: b });
            have b.tag == 5 by { close(); }
        }
    }
}
```

```expect
fail: could not abstract `branch ensuring` fact
```
