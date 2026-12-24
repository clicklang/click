# a named resource opens and folds under another name

The body binds a pointer. A fold finds the pointer the opening showed, whether it
names its result as before, names it anew, or does not name it.

```c filename=a_named_resource_opens_and_folds_under_another_name.c
int32 renamed() {
    return 0;
}

int32 unnamed() {
    return 0;
}
```

```click
resource hs(k: int32) { let q: int32* where 0 == 0; owns *q; }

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
```

```expect
pass
```
