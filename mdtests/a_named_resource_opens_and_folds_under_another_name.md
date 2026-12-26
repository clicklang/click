# a named resource opens and folds under another name

The body binds a pointer. A fold finds the pointer the opening showed, whether it
names its result as before, names it anew, or does not name it. It also uses what the
opening showed of that pointer, such as `q[0] == 7`.

```c filename=a_named_resource_opens_and_folds_under_another_name.c
int32 renamed() {
    return 0;
}

int32 unnamed() {
    return 0;
}

int32 with_a_value() {
    return 0;
}
```

```click
resource hs(k: int32) { let q: int32* where 0 == 0; owns *q; }
resource hv(k: int32) { let q: int32* where 0 == 0; owns *q; fact q[0] == 7; }

verifying "a_named_resource_opens_and_folds_under_another_name.c";

int32 renamed() {
    consumes a: hs(0);
    produces c: hs(0);
    ensures result == 0;
} by {
    let { q: p } = unfold(a);
    let c = fold(hs(0));
    step();
    close();
}

int32 unnamed() {
    consumes a: hs(0);
    produces hs(0);
    ensures result == 0;
} by {
    let { q: p } = unfold(a);
    fold(hs(0));
    step();
    close();
}

int32 with_a_value() {
    consumes a: hv(0);
    produces c: hv(0);
    ensures result == 0;
} by {
    let { q: p } = unfold(a);
    let c = fold(hv(0));
    step();
    close();
}
```

```expect
pass
```
