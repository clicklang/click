# An iterated clause's guard compares its cell as stored

The cast hid that `o[k]` is a `uint8`: the clause read a 4-byte cell the body
does not own, so `f` could change it while the resource was folded and gain
`d[1]`. `g` returns 7.

```c filename=an_iterated_guard_cell_cast_is_refused.c
void f(int *d, int *w) { w[1] = 0; w[1] = 1; d[1] = 7; }
int g(int *d, int *w) { d[1] = 5; f(d, w); return d[1]; }
```

```click
verifying "an_iterated_guard_cell_cast_is_refused.c";

resource c(d: int32*, o: uint8*) {
    owns o[0..2];
    forall (k: int32) where 1 <= k and k < 2 {
        if (o[k] as int32) == 1 { owns d[k..k + 1]; }
    }
}

void f(int32* d, int32* w) {
    owns (w as (uint8*))[0..2];
    owns w[1..2];
    ensures 1 == 1;
} by {
    step();
    have forall (k: int32) { 1 <= k and k < 2 implies w[k] == 0 } by {
        intro() { intro() { have k == 1; close(); } }
    }
    fold(c(d, w as (uint8*))[..]);
    fold(c(d, w as (uint8*)));
    step();
    unfold(c(d, w as (uint8*)));
    unfold(c(d, w as (uint8*))[1]);
    step();
    step_until(function.exit);
    close();
}

int32 g(int32* d, int32* w) {
    owns (w as (uint8*))[0..2];
    owns w[1..2];
    owns d[1..2];
    ensures result == 5;
}
```

```expect
fail: the guard must compare the guard cell as it is stored, not the cast `(o[k] as int32)`
```
