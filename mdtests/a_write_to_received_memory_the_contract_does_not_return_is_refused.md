# A write to received memory the contract does not return is refused

`f` writes the cell `give` hands it and passes it to `put`. Its contract does
not say so, and a caller would keep what it knew of `*o`.

```c filename=undeclared_write.c
void give(int *o);
void put(int *o);

void f(int *o) {
    give(o);
    *o = 3;
    put(o);
}
```

```click
verifying "undeclared_write.c";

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
fail: write to `o` is outside the mutable footprint
```
