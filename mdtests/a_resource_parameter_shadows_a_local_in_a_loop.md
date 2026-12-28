# A resource's parameter is its own where a function has a variable of its name

`pair` calls its second cell `tmp` and its field `n`. `f` has a different `tmp`
and a different `n`, and opens and closes `pair(p, other)` inside a loop: the
body means `other` and the instance's `n` throughout.

```c filename=shadowed_parameter.c
int f(int *p, int *other, int *tmp, int n) {
    int i = 0;
    *tmp = 5;
    while (i < 3) {
        *other = 1;
        i = i + 1;
    }
    return *tmp;
}
```

```click
verifying "shadowed_parameter.c";

resource cell(q: int32*) {
    field v: int32;
    owns *q;
    fact *q == v;
}

resource pair(p: int32*, tmp: int32*) {
    field n: int32;
    owns *p;
    owns c: cell(tmp);
    fact c.v == n;
}

int32 f(int32* p, int32* other, int32* tmp, int32 n) {
    owns s: pair(p, other);
    owns *tmp;
    ensures result == 5;
} by {
    step();
    step();
    step_until(loop(0).entry);
    loop {
        owns s: pair(p, other);
        owns *tmp;
        invariant 0 <= i and i <= 3;
        invariant *tmp == 5;
        decreases 3 - i;
        initialize by close();
        maintain by {
            let { c: k } = unfold(s);
            unfold(k);
            step();
            step();
            let k = fold(cell(other), { v: *other });
            let s = fold(pair(p, other), { n: k.v, c: k });
        }
    }
    step_until(function.exit);
}
```

```expect
pass
```
