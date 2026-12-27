# A member opened after two calls gives back its range

`give` returns the array and keeps `o[i]`. The proof opens both the array and its
member `i` at the end, where the member's cell is `p[i]`.

```c filename=a_member_opened_after_two_calls_gives_back_its_range.c
void give(int *p, int *o, int n, int i);
void wipe(int *q);

int f(int *p, int *o, int n, int i) {
    give(p, o, n, i);
    wipe(p + i);
    o[i] = 1;
    return 0;
}
```

```click
verifying "a_member_opened_after_two_calls_gives_back_its_range.c";

resource slots(p: int32*, o: int32*, n: int32) {
    owns o[0..n];
    forall (k: int32) where 0 <= k and k < n {
        if o[k] == 0 { owns p[k..k + 1]; }
    }
}

extern void give(int32* p, int32* o, int32 n, int32 i) {
    requires 0 <= i and i < n;
    owns slots(p, o, n);
    ensures o[i] == old(o[i]);
}

extern void wipe(int32* q) {
    consumes q[0..1];
    produces uninitialized(q[0..1]);
}

int32 f(int32* p, int32* o, int32 n, int32 i) {
    owns slots(p, o, n);
    requires 0 <= i and i < n;
    requires o[i] == 0;
    produces uninitialized(p[i..i + 1]);
} by {
    step();
    unfold(slots(p, o, n));
    unfold(slots(p, o, n)[i]);
}
```

```expect
pass
```
