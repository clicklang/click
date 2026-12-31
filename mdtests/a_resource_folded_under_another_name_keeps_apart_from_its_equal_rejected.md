# a resource folded under another name is still not its equal

`a` and `b` hide different pointers. Folding what `a` hid as `c` does not make
the pointer `b` hides the same one.

```c filename=a_resource_folded_under_another_name.c
int32 f() {
    return 0;
}
```

```click
resource hs(k: int32) { let q: int32* where 0 == 0; owns *q; }

verifying "a_resource_folded_under_another_name.c";

int32 f() {
    consumes a: hs(0);
    consumes b: hs(0);
    produces c: hs(0);
    produces d: hs(0);
    ensures result == 0;
} by {
    let { q: p } = unfold(a);
    let c = fold(hs(0));
    let { q: r } = unfold(b);
    have p == r by { close(); }
    let d = fold(hs(0));
    step();
    close();
}
```

```expect
fail: could not establish `p == r`
```
