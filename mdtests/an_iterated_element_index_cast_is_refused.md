# An iterated element's index cannot be narrowed

At `k == 256` the clause owns `d[0]`, as written. Read without the cast it owned
`d[256]`.

```c filename=an_iterated_element_index_cast_is_refused.c
int f(int *d, int *o) { d[256] = 5; return 1; }
```

```click
verifying "an_iterated_element_index_cast_is_refused.c";

resource r(d: int32*, o: int32*) {
    owns o[0..257];
    forall (k: int32) where 256 <= k and k < 257 {
        if o[k] == 1 { owns d[(k as uint8)..(k as uint8) + 1]; }
    }
}

int32 f(int32* d, int32* o) {
    requires o[256] == 1;
    owns r(d, o);
    ensures result == 1;
} by {
    unfold(r(d, o));
    unfold(r(d, o)[256]);
    step();
    fold(r(d, o)[256]);
    fold(r(d, o));
    step();
}
```

```expect
fail: casts the index or a constant to a type that may not hold its value
```
