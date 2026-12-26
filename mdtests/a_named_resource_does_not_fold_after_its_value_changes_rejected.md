# a named resource does not fold after its value changes

The body says the cell it hides holds 7. The program stores 8 there, so what the
opening showed no longer closes the body.

```c filename=a_named_resource_does_not_fold_after_its_value_changes.c
int32 g(int32** s) {
    **s = 8;
    return 0;
}
```

```click
resource bx(s: int32**) { owns *s; let q: int32* where s[0] == q; owns *q; fact q[0] == 7; }

verifying "a_named_resource_does_not_fold_after_its_value_changes.c";

int32 g(int32** s) {
    consumes a: bx(s);
    produces bx(s);
    ensures result == 0;
} by {
    let { q: p } = unfold(a);
    step();
    fold(bx(s));
    step();
    close();
}
```

```expect
fail: requires p[0] == 7
```
