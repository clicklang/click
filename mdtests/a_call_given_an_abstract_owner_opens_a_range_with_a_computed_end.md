# A call given an abstract owner opens a range with a computed end

The call opens the resource beside the owner it is lent, to see which memory
that resource holds. Its body reads no state, so its bounds are computed
without any memory. Computing `k + 1` once asked for the memory's heap and
crashed.

```c filename=t.c
void tick(int *d);

int f(int *a, int *b) {
    int before = b[2];
    tick(a);
    return b[2] - before;
}
```

```click
verifying "t.c";

abstract resource stash(d: int32*);

resource one(q: int32*, k: int32) {
    owns q[k..k + 1];
}

resource twice(q: int32*, k: int32) {
    owns q[k..2 * k];
}

extern void tick(int32* d) {
    owns stash(d);
}

int32 f(int32* a, int32* b) {
    owns stash(a);
    owns one(a, 1);
    owns twice(b, 1);
    owns b[2..3];
    ensures result == 0;
}
```

```expect
pass
```
