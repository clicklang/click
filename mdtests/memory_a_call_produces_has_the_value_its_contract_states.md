# Memory a call produces has the value its contract states

`give` hands the cell back holding 9. Its value from before the call is
forgotten, and the one its contract states is what `f` returns.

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

extern void take(int32* o) {
    consumes o[0..1];
    ensures *o == 7;
}

extern void give(int32* o) {
    produces o[0..1];
    ensures *o == 9;
}

int32 f(int32* o) {
    owns o[0..1];
    ensures result == 9;
}
```

```expect
pass
```
