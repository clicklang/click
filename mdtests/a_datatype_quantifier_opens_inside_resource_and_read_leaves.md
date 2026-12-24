# A datatype quantifier opens inside resource and read leaves

`obtain`, `instantiate` and `witness` replace a datatype variable that occurs
in the index of a `separate(...)` or `defined(...)` leaf, so a guard stated at
the chosen value is discharged there. The false neighbor is
`mdtests/an_opened_datatype_quantifier_replaces_its_variable_inside_a_resource_leaf.md`.

```click
spec enum Tag { Zero, One, }

function index(t: Tag) -> int32 {
    match t { Tag::Zero => 0, Tag::One => 1, }
}

theorem separated_tag_is_zero(p: int32*, q: int32*) {
    requires exists (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) };
    requires forall (t: Tag) {
        separate(memory(p[index(t)]), memory(q[0])) implies index(t) == 0
    };
    ensures exists (t: Tag) { index(t) == 0 } by {
        let w = obtain(exists (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) });
        instantiate(forall (t: Tag) {
            separate(memory(p[index(t)]), memory(q[0])) implies index(t) == 0
        }, w);
        witness(w);
        close();
    }
}

theorem separation_at_a_stated_tag(p: int32*, q: int32*, a: Tag) {
    requires separate(memory(p[index(a)]), memory(q[0]));
    ensures exists (t: Tag) { separate(memory(p[index(t)]), memory(q[0])) } by {
        witness(a);
        close();
    }
}

theorem defined_read_at_a_stated_tag(p: int32[], a: Tag) {
    requires defined(p[index(a)]);
    requires forall (t: Tag) { defined(p[index(t)]) implies index(t) == 0 };
    ensures index(a) == 0 by {
        instantiate(forall (t: Tag) { defined(p[index(t)]) implies index(t) == 0 }, a);
        close();
    }
}
```

```expect
pass
```
