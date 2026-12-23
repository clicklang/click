# An iterated element may cast its index to a type that holds it

`int32` and `int64` hold every index, and `uint8` holds 1.

```c filename=an_iterated_element_cast_that_keeps_its_value.c
int f(int *d, int *o) { d[4] = 5; return 1; }
```

```click
verifying "an_iterated_element_cast_that_keeps_its_value.c";

resource r(d: int32*, o: int32*) {
    owns o[0..4];
    forall (k: int32) where 0 <= k and k < 4 {
        if o[k] == 1 { owns d[(k as int32) + (1 as uint8)..k + 2]; }
    }
}

int32 f(int32* d, int32* o) {
    requires o[3] == 1;
    owns r(d, o);
    ensures result == 1;
} by {
    unfold(r(d, o));
    unfold(r(d, o)[3]);
    step();
    fold(r(d, o)[3]);
    fold(r(d, o));
    step();
}
```

```expect
pass
```
