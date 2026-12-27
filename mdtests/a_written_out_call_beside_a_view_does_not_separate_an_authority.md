# A written-out call beside a view does not separate an authority

The authority to create and destroy members of a family holds no bytes, so the
call given it writes none there. A step with search disabled leaves it out of
what must be separate from the viewed `*p`, as one with search does.

```c filename=t.c
void use(int k, int *q);

int viewed(int k, int *q, const int *p) {
    use(k, q);
    return p[0];
}
```

```click checked-only
verifying "t.c";

abstract resource tok(k: int32);

authorized resource mem(q: int32*) {}

extern void use(int32 k, int32* q) {
    owns tok(k);
    owns authority(mem(q));
}

int32 viewed(int32 k, int32* q, const int32* p) {
    owns tok(k);
    owns authority(mem(q));
    views *p;
    ensures result == p[0];
} by {
    step();
    step();
    close();
    close();
    have result == p[0] by {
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
pass
```
