# A theorem that compares addresses without reading holds across states

`old(p)` and `p` are one address, and `shift` reads neither array. `flip` reads
both and compares no address.

```c filename=a_theorem_that_only_compares_addresses_holds_across_states.c
void w(int *p) { p[0] = 1; }
```

```click
verifying "a_theorem_that_only_compares_addresses_holds_across_states.c";

theorem shift(q: int32*, r: int32*) {
    requires q == r;
    ensures q + 1 == r + 1 by { rewrite(q, r); close(); }
}

theorem flip(q: int32*, r: int32*) {
    requires q[0] != r[0];
    ensures r[0] != q[0] by { close(); }
}

void w(int32* p) {
    owns p[0..1];
    requires p[0] == 7;
    ensures p[0] != old(p[0]);
} by {
    step_until(function.exit);
    apply(shift(old(p), p));
    apply(flip(old(p), p));
    close();
}
```

```expect
pass
```
