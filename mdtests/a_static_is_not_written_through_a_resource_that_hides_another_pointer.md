# A static is not written through a resource that hides another pointer

Nothing says that the hidden pointer is `&t::s`.

```c filename=t.c
static int s;
void f(void) { s = 6; }
```

```click
verifying "t.c";

resource cell(p: int32*) { owns *p; }
resource hides(k: int32) {
    let q: int32* where 0 == 0;
    owns cell(q);
    fact q != 0;
}

void f() {
    owns hides(0);
} by {
    let { q: a } = unfold(hides(0));
    unfold(cell(a));
    step();
    fold(cell(a));
    fold(hides(0));
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact `owns s[0..1]`
```
