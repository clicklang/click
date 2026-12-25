# A cast around arithmetic in an iterated element is refused

The `int32` cast wraps the sum, so at `k == 3` the clause owns
`d[-4294967293]`. Read without the cast it owned `d[3]`.

```c filename=an_iterated_element_sum_cast_is_refused.c
int f(int *d, int *o) { d[3] = 5; return 1; }
```

```click
verifying "an_iterated_element_sum_cast_is_refused.c";

resource r(d: int32*, o: int32*) {
    owns o[0..8];
    forall (k: int32) where 0 <= k and k < 8 {
        if o[k] == 1 { owns d[((((k as int64) + (2147483647 as int64) + (1 as int64)) as int32) as int64) - (2147483647 as int64) - (1 as int64)..((((k as int64) + (2147483647 as int64) + (1 as int64)) as int32) as int64) - (2147483647 as int64) - (1 as int64) + (1 as int64)]; }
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
fail: has a cast that may change its value
```
