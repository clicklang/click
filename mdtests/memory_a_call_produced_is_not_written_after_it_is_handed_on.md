# Memory a call produced is not written after it is handed on

`f` receives the cell from `give` and passes it to `put`. The store after that
is to memory `f` no longer owns.

```c filename=write_after_put.c
void give(int *o);
void put(int *o);

void f(int *o) {
    give(o);
    put(o);
    *o = 3;
}
```

```click
verifying "write_after_put.c";

extern void give(int32* o) {
    produces o[0..1];
}

extern void put(int32* o) {
    consumes o[0..1];
}

void f(int32* o) {
    ensures true;
}
```

```expect
fail: missing resource fact
```
