# A new block does not hold what an ended one did

`make` may return the address that `end` freed. Its cells are read at the call that
made it, not at the one that ended the old block.

```c filename=t.c
void end(int *p);
int *make(void);
int f(int *p) {
    int before = p[0];
    end(p);
    int *r = make();
    int same = r[0] == before;
    end(r);
    return same;
}
```

```click
verifying "t.c";

resource block(p: int32*) {
    owns p[0..4];
    owns allocation(p, 16);
    fact p != 0;
}

extern void end(int32* p) {
    consumes block(p);
}

extern int32* make() {
    produces block(result);
}

int32 f(int32* p) {
    consumes block(p);
    ensures result == 1;
}
```

```expect
fail: `ensures result == 1` failed
```
