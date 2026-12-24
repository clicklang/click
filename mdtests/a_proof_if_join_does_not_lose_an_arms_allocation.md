# A proof `if` join does not lose an arm's allocation

The proof splits on `error` without a C branch. The `then` arm folds an empty
`pack(p, error)` and still owns the block, which the join would lose.

```c filename=settle.c
int settle(int *p, int error) {
    int r = 0;
    return r;
}
```

```click
verifying "settle.c";

resource hold(p: int32*) {
    owns allocation(p, 4);
    owns p[0..1];
}

resource pack(p: int32*, error: int32) {
    if error == 0 {
        owns allocation(p, 4);
        owns p[0..1];
    }
}

int32 settle(int32* p, int32 error) {
    consumes hold(p);
    produces pack(p, error);
} by {
    step();
    step();
    unfold(hold(p));
    if error != 0 ensuring {
        owns pack(p, error);
    } then {
        fold(pack(p, error));
    } else {
        fold(pack(p, error));
    }
    step();
    close();
}
```

```expect
fail: an arm owns an allocation that the joined state does not keep
```
