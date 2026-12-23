# A branch join may lose a folded resource that is empty

`pack(p, 1)` can hold a block for some arguments, but here it opens to nothing,
so the join may leave it behind.

```c filename=choose.c
int choose(int *p, int error) {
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
verifying "choose.c";

resource pack(p: int32*, error: int32) {
    if error == 0 {
        owns allocation(p, 4);
        owns p[0..1];
    }
}

int32 choose(int32* p, int32 error) {
    ensures result == 0 or result == 1;
} by {
    step();
    branch ensuring {
        fact r == 0 or r == 1;
    } {
        true => { step(); fold(pack(p, 1)); }
        false => { step(); }
    }
    step();
    close();
}
```

```expect
pass
```
