# A wrapper opens over a member with unwritten bytes

`held` owns only `member(p)`, whose bytes may be unwritten. Opening it records
that they are, and changes nothing else.

```c filename=t.c
int run(void) {
    int *p = malloc(4);
    if (p == 0) {
        return 0;
    }
    free(p);
    return 1;
}
```

```click
authorized resource member(p: int32*) {
    owns uninitialized(p[0..1]);
}

resource held(p: int32*) {
    owns member(p);
}

verifying "t.c";

int32 run() {
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    create(authority(member(p)));
    create(member(p));
    fold(held(p));
    unfold(held(p));
    destroy(member(p));
    destroy(authority(member(p)));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
