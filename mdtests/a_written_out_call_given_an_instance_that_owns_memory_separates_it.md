# A written-out call given an instance that owns memory separates it

`box(q)` has a field and owns `*q`, which the call may write. A step with
search disabled needs it proved separate from the viewed `*p`. Only an instance
that owns no memory is left out.

```c filename=t.c
void use(int *q);

int viewed(int *q, const int *p) {
    use(q);
    return p[0];
}
```

```click checked-only
verifying "t.c";

abstract resource tok(k: int32);

resource box(p: int32*) {
    field value: int32;
    owns *p;
    fact *p == value;
}

extern void use(int32* q) {
    owns tok(1);
    owns b: box(q);
}

int32 viewed(int32* q, const int32* p) {
    owns tok(1);
    owns b: box(q);
    views *p;
    ensures result == old(p[0]);
} by {
    step();
    step();
    close();
    have result == old(p[0]) by {
        close();
    }
    close();
}

termination by {
    check_termination_local("viewed");
    check_termination_component("viewed", normal);
    check_termination_callbacks();
    close();
}
```

```expect
fail: required evidence: separate(box(q), memory(p[0]))
```
