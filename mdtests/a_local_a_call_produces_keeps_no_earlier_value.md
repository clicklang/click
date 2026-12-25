# A local a call produces keeps no earlier value

`f` lends out its local for good with `take`, and `give` hands it back. The
local's own value is forgotten with the cell's.

```c filename=take_give_local.c
void take(int *o);
void give(int *o);

int f(void) {
    int x = 0;
    take(&x);
    give(&x);
    return x;
}
```

```click
verifying "take_give_local.c";

extern void take(int32* o) {
    consumes o[0..1];
    ensures *o == 7;
}

extern void give(int32* o) {
    produces o[0..1];
}

int32 f() {
    ensures result == 7;
}
```

```expect
fail: result == 7
```
