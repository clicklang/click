# A named child's argument is a declared parameter of its parent

The companion of `a_named_childs_undeclared_argument_is_refused.md`: `r`
declares `tmp`, so each function says which cell the child holds, inside a loop
too. `g` lends `f` its own `tmp` and keeps `*y`.

```c filename=declared_child_argument.c
void f(int *p, int *tmp) {
    int i = 0;
    while (i < 3) {
        *tmp = 1;
        i = i + 1;
    }
}

int g(int *p, int *tmp, int *y) {
    *y = 5;
    while (1) {
        f(p, tmp);
        return *y;
    }
}
```

```click
verifying "declared_child_argument.c";

resource cell(q: int32*) {
    field v: int32;
    owns *q;
    fact *q == v;
}

resource r(p: int32*, tmp: int32*) {
    field w: int32;
    owns *p;
    owns c: cell(tmp);
    fact c.v == w;
}

void f(int32* p, int32* tmp) {
    owns s: r(p, tmp);
} by {
    step_until(loop(0).entry);
    loop {
        owns s: r(p, tmp);
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        initialize by close();
        maintain by {
            let { c: k } = unfold(s);
            unfold(k);
            step();
            step();
            let k = fold(cell(tmp), { v: *tmp });
            let s = fold(r(p, tmp), { w: k.v, c: k });
        }
    }
    step_until(function.exit);
}

int32 g(int32* p, int32* tmp, int32* y) {
    consumes *p;
    consumes *tmp;
    owns *y;
    produces s: r(p, tmp);
    ensures result == 5;
} by {
    step_until(loop(0).entry);
    loop {
        owns *p;
        owns *tmp;
        owns *y;
        invariant *y == 5;
        decreases 0;
        initialize by close();
        maintain by {
            let k = fold(cell(tmp), { v: *tmp });
            let s = fold(r(p, tmp), { w: k.v, c: k });
            step_until(function.exit);
        }
    }
    step_until(function.exit);
}
```

```expect
pass
```
