# A branch join does not lose an arm's allocation

When `error` is nonzero, `pack(p, error)` is empty, so folding it leaves the
arm owning the block itself. The joined state would keep only `pack`, and the
block would be neither freed nor returned: `leak` could take a block, give
nothing back and still verify. The form that frees the block there is
[conditional_deallocation_join.md](conditional_deallocation_join.md).

```c filename=settle.c
int settle(int *p, int error) {
    int r;
    if (error != 0) {
        r = 1;
    } else {
        r = 0;
    }
    return r;
}

int leak(int *p) {
    int r = settle(p, 1);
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
    unfold(hold(p));
    step();
    branch {
        true => { step(); fold(pack(p, error)); }
        false => { step(); fold(pack(p, error)); }
    }
    step();
    close();
}

int32 leak(int32* p) {
    consumes hold(p);
} by {
    step();
    step();
    unfold(pack(p, 1));
    step_until(function.exit);
    close();
}
```

```expect
fail: an arm owns an allocation that the joined state does not keep
```
