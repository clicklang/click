# An iterated clause's guard cell cannot be narrowed

At `o[0] == 257` the written guard holds and the clause owns `d[0]`. Read without
the casts it does not, and `f` returned both `r` and `d[0]`.

```c filename=an_iterated_guard_cell_narrowed_is_refused.c
int f(int *d, int *o) { o[0] = 257; return 1; }
```

```click
verifying "an_iterated_guard_cell_narrowed_is_refused.c";

resource r(d: int32*, o: int32*) {
    owns o[0..1];
    forall (k: int32) where 0 <= k and k < 1 {
        if ((o[k] as uint8) as int32) == 1 { owns d[k..k + 1]; }
    }
}

int32 f(int32* d, int32* o) {
    owns d[0..1];
    consumes o[0..1];
    produces r(d, o);
    ensures result == 1;
} by {
    step();
    have forall (k: int32) { 0 <= k and k < 1 implies o[k] != 1 } by {
        intro() { intro() { have k == 0; close(); } }
    }
    fold(r(d, o)[..]);
    fold(r(d, o));
    step();
}
```

```expect
fail: the guard must compare the guard cell as it is stored
```
