# An iterated clause's guard must read cells at or above an unsigned start

The guard reads `o[k]` for `k` in `lo..0`, below `o[0u32..n]`. Comparing the
signed `lo` with the unsigned start converts it, so `0u32 <= lo` holds for every
`lo`. Changing the guard while the resource is folded would forge `d[-2]`.

```c filename=iterated_clause_guard_below_an.c
void f(int *d, int *o) { o[-2] = 0; o[-1] = 0; o[-2] = 1; d[-2] = 7; }
int g(int *d, int *o) { d[-2] = 5; f(d, o); return d[-2]; }
```

```click
resource c(d: int32*, o: int32*, n: uint32, lo: int32) {
    owns o[0u32..n];
    forall (k: int32) where lo <= k and k < 0 { if o[k] == 1 { owns d[k..k + 1]; } }
}
verifying "iterated_clause_guard_below_an.c";
void f(int32* d, int32* o) {
    owns o[0u32..8u32];
    owns o[-2..0];
    ensures 1 == 1;
} by {
    step(); step();
    have forall (k: int32) { -2 <= k and k < 0 implies o[k] == 0 } by { intro() { intro() { if k == -2 { close(); } else { have k == -1; close(); } } } }
    fold(c(d, o, 8u32, -2)[..]);
    fold(c(d, o, 8u32, -2));
    step();
    unfold(c(d, o, 8u32, -2));
    unfold(c(d, o, 8u32, -2)[-2]);
    step();
    step_until(function.exit);
    close();
}
int32 g(int32* d, int32* o) { owns o[0u32..8u32]; owns o[-2..0]; owns d[-2..-1]; ensures result == 5; }
```

```expect
fail: resource `c` iterated ownership clause
```
