# A wrapper does not make its member's bytes written

The false twin of
[a_wrapper_opens_over_a_member_with_unwritten_bytes.md](a_wrapper_opens_over_a_member_with_unwritten_bytes.md):
`*p` is read after the wrapper and the member are opened.

```c filename=t.c
int run(void) {
    int *p = malloc(4);
    if (p == 0) {
        return 0;
    }
    int y = *p;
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
fail: read of uninitialized storage
```
