# Memory a call produces keeps no earlier value

`take` keeps the cell and leaves 7 in it. `give` hands the same cell back and
says nothing about its contents, so a `give` that stores 9 first meets its
contract, and `f` need not return 7.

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
}

int32 f(int32* o) {
    owns o[0..1];
    ensures result == 7;
}
```

```expect
fail: result == 7
```
