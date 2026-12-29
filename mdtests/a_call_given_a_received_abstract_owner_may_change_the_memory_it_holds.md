# A call given a received abstract owner may change the memory it holds

`go` receives the owner from its caller and never moves the cell in itself.
`bump` still writes 7 through the owner, so `*p` is not its entry value.

```c filename=t.c
void put(int *p);
void take(int *p);

void bump(int *p) {
    take(p);
    *p = 7;
    put(p);
}

int go(int *p) {
    bump(p);
    take(p);
    return *p;
}
```

```click
verifying "t.c";

resource cell(p: int32*) {
    owns *p;
}

abstract resource held(p: int32*);

extern void put(int32* p) {
    moves_in cell(p);
    produces held(p);
}

extern void take(int32* p) {
    consumes held(p);
    moves_out cell(p);
}

void bump(int32* p) {
    owns held(p);
} by {
    step();
    unfold(cell(p));
    step();
    fold(cell(p));
    step();
    step_until(function.exit);
}

int32 go(int32* p) {
    consumes held(p);
    produces *p;
    ensures result == old(*p);
} by {
    step();
    step();
    unfold(cell(p));
    step_until(function.exit);
    close();
}
```

```expect
fail: result == old(*p)
```
