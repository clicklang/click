# An opened datatype quantifier replaces its variable inside a resource leaf

`t` occurs only in the index of the separation. The two premises hold when
`q` is `p + 1`: the tag `obtain` names is then `Zero`, and nothing is known
about `a`. Opening either quantifier used to keep its bound variable inside
`separate(...)`, so the tag `obtain` names discharged the guard at `a`, and
the false claim verified.

```click
spec enum Tag { Zero, One, }

function index(t: Tag) -> int32 {
    match t { Tag::Zero => 0, Tag::One => 1, }
}

theorem every_tag_is_zero(p: int32*, q: int32*, a: Tag) {
    requires exists (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) };
    requires forall (t: Tag) {
        separate(memory(p[index(t)]), memory(q[0])) implies index(t) == 0
    };
    ensures index(a) == 0 by {
        let w = obtain(exists (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) });
        instantiate(forall (t: Tag) {
            separate(memory(p[index(t)]), memory(q[0])) implies index(t) == 0
        }, a);
        close();
    }
}
```

```expect
fail: could not establish `index(a) == 0`
```
