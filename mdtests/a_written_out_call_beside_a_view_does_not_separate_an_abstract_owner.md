# A written-out call beside a view does not separate an abstract owner

`viewed` holds `tok(1)` and the view of `p[0..n]` as parts of one state, so the
call given the owner cannot write what is viewed. Nor can one given two owners. A step with search disabled
asks for no more than one with search does.

```c filename=t.c
void use(int k);
void use2(int k, int j);

int viewed(const int *p, int n, int i) {
    use(1);
    return p[i];
}

int two(const int *p) {
    use2(1, 2);
    return p[0];
}
```

```click checked-only
verifying "t.c";

abstract resource tok(k: int32);

extern void use(int32 k) {
    owns tok(k);
}

extern void use2(int32 k, int32 j) {
    owns tok(k);
    owns tok(j);
}

int32 viewed(const int32* p, int32 n, int32 i) {
    owns tok(1);
    views p[0..n];
    requires 0 <= i and i < n;
    ensures result == p[i];
} by {
    step();
    step();
    close();
    have result == p[i] by {
        close();
    }
    close();
}

int32 two(const int32* p) {
    owns tok(1);
    owns tok(2);
    views *p;
    ensures result == p[0];
} by {
    step();
    step();
    close();
    have result == p[0] by {
        close();
    }
    close();
    close();
}

termination by {
    check_termination_local("viewed");
    check_termination_component("viewed", normal);
    check_termination_local("two");
    check_termination_component("two", normal);
    check_termination_callbacks();
    close();
}
```

```expect
pass
```
