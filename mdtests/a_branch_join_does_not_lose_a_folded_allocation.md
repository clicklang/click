# A branch join does not lose a block an arm holds folded

The arm for a nonzero `error` still owns the block inside `hold(p)`. The join
keeps only `pack(p, error)`, which is empty there.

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
        true => { step(); fold(hold(p)); fold(pack(p, error)); }
        false => { step(); fold(pack(p, error)); }
    }
    step();
    close();
}
```

```expect
fail: an arm owns an allocation that the joined state does not keep
```
