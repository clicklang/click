# A constant cast in an iterated element must hold its value

`(257 as uint8)` is 1, not 257.

```c filename=an_iterated_element_constant_cast_is_refused.c
int f(int *d, int *o) { return 1; }
```

```click
verifying "an_iterated_element_constant_cast_is_refused.c";

resource r(d: int32*, o: int32*) {
    owns o[0..1];
    forall (k: int32) where 0 <= k and k < 1 {
        if o[k] == 1 { owns d[k + (257 as uint8)..k + (257 as uint8) + 1]; }
    }
}

int32 f(int32* d, int32* o) { ensures result == 1; }
```

```expect
fail: casts the index or a constant to a type that may not hold its value
```
