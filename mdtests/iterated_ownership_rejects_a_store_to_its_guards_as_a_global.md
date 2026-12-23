# A store to a guard cell under another name is refused

`q` is an opaque call result equal to `&G[0]`. The clause names its guard cells
through `q` while `G[0]` is 1, so it holds no element. The store through `G`
then clears that guard. If the store were accepted without the store rule, `f`
could take out `data[0]`, which it never owned, and `g` would verify although
it returns 7. A clause that names its guards as the store does,
`cells(data, &G[0])`, lets Click check the store.

```c filename=iterated_ownership_rejects_a_store_to_its_guards_as_a_global.c
int G[1];
int* where(void) { return G; }
void f(int* data) {
    int* q;
    q = where();
    G[0] = 1;
    G[0] = 0;
    data[0] = 7;
}
int g(int* data) {
    data[0] = 1;
    f(data);
    return data[0];
}
```

```click
resource cells(data: int32*, occ: int32*) {
    owns occ[0..1];
    forall (k: int32) where 0 <= k and k < 1 {
        if occ[k] == 0 { owns data[k..k + 1]; }
    }
}
verifying "iterated_ownership_rejects_a_store_to_its_guards_as_a_global.c";
int32* where() { ensures result == &G[0]; }
void f(int32* data) {
    owns G[0..1];
} by {
    step(); step(); step(); step();
    have q == &G[0];
    have q[0] == 1 by { rewrite(q, &G[0]); close(); }
    have forall (k: int32) { 0 <= k and k < 1 implies q[k] == 1 } by {
        intro() { intro() { have k == 0; rewrite(k, 0); close(); } }
    }
    fold(cells(data, q)[..]);
    step();
    have q[0] == 0 by { rewrite(q, &G[0]); close(); }
    unfold(cells(data, q)[0]);
    step();
    step_until(function.exit);
    close();
}
int32 g(int32* data) {
    owns G[0..1];
    owns data[0..1];
    ensures result == 1;
}
```

```expect
fail: this store may change a guard cell of the iterated ownership of `cells`
```
