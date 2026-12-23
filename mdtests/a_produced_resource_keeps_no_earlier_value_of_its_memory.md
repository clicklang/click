# A produced resource keeps no earlier value of its memory

`give` hands back a resource that owns the cell. Opening it shows the cell
as `give` left it, not as `take` did.

```c filename=take_give.c
void take(int *o);
void give(int *o);

int f(int *o) {
    take(o);
    give(o);
    return *o;
}
```

```click
verifying "take_give.c";

resource cell(p: int32*) {
    owns p[0..1];
}

extern void take(int32* o) {
    consumes o[0..1];
    ensures *o == 7;
}

extern void give(int32* o) {
    produces cell(o);
}

int32 f(int32* o) {
    consumes o[0..1];
    produces cell(o);
    ensures result == 7;
} by {
    step();
    step();
    unfold(cell(o));
    step();
    fold(cell(o));
    close();
}
```

```expect
fail: result == 7
```
