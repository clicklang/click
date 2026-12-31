# a leak of one of two packed resources is reported

`two(0)` holds two boxes, each with an allocation of its own. `lose` takes both
and returns one, so the other allocation is leaked.

```c filename=a_leak_of_one_of_two_packed_resources_is_reported_rejected.c
void put(int32 *p) {
}

void lose() {
}

void run(int32 *a, int32 *b) {
    put(a);
    put(b);
    lose();
}
```

```click
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource two(k: int32) { owns box(k); owns box(k); }

verifying "a_leak_of_one_of_two_packed_resources_is_reported_rejected.c";

void put(int32* p) {
    consumes allocation(p, 4);
    consumes p[0..1];
    produces box(0);
} by {
    fold(blk(p));
    fold(box(0));
    step_until(function.exit);
    close();
}

void lose() {
    consumes two(0);
    produces box(0);
} by {
    unfold(two(0));
    let { q: x } = unfold(box(0));
    fold(box(0));
    step_until(function.exit);
    close();
}

void run(int32* a, int32* b) {
    consumes allocation(a, 4);
    consumes a[0..1];
    consumes allocation(b, 4);
    consumes b[0..1];
    produces box(0);
} by {
    step();
    step();
    fold(two(0));
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: live allocation obligation was neither returned nor freed
```
