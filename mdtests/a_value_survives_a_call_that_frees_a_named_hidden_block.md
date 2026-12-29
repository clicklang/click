# A value survives a call that frees a hidden block

`c(x)` hides a block and says that it is the one at `x`. The call that frees it
writes nothing else, so the caller still knows `g`.

```c filename=t.c
int g;

void drop(int *x);

int f(int *x) {
    drop(x);
    return g;
}
```

```click
verifying "t.c";

resource c(x: int32*) {
    let q: int32* where 0 == 0;
    owns allocation(q, 8);
    owns q[0..2];
    fact q == x;
}

extern void drop(int32* x) {
    consumes c(x);
}

int32 f(int32* x) {
    owns g;
    requires g == 4;
    consumes c(x);
    ensures result == 4;
}
```

```expect
pass
```
