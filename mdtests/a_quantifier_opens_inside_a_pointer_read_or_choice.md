# A quantifier opens inside a pointer read or choice

`obtain`, `instantiate`, `witness` and `intro` replace the variable in the
address a pointer is read from and in a conditional pointer, for every binder
type. The false neighbors are
`mdtests/an_opened_quantifier_replaces_its_variable_inside_a_pointer_read.md`,
`mdtests/an_opened_quantifier_replaces_its_variable_inside_a_pointer_word.md`
and
`mdtests/an_opened_quantifier_replaces_its_variable_inside_a_conditional_pointer.md`.

```click
spec enum Tag { Zero, One, }

function index(t: Tag) -> int32 {
    match t { Tag::Zero => 0, Tag::One => 1, }
}

theorem null_entry(pp: int32**, a: int32, n: int32) {
    requires pp[a] == 0;
    requires forall (i: int32) { pp[i] == 0 implies n == 7 };
    ensures n == 7 by {
        instantiate(forall (i: int32) { pp[i] == 0 implies n == 7 }, a);
        close();
    }
}

theorem entry_address(pp: int32**, a: int32) {
    requires (pp[a] as uint64) == 8u64;
    ensures exists (i: int32) { (pp[i] as uint64) == 8u64 } by {
        witness(a);
        close();
    }
}

theorem entry_by_tag(pp: int32**, q: int32*, a: Tag, n: int32) {
    requires pp[index(a)] == q;
    requires forall (t: Tag) { pp[index(t)] == q implies n == 7 };
    ensures n == 7 by {
        instantiate(forall (t: Tag) { pp[index(t)] == q implies n == 7 }, a);
        close();
    }
}

theorem entry_of_a_table(ppp: int32**, q: int32*, n: int32) {
    requires exists (r: int32**) { r[1] == q };
    requires forall (r: int32**) { r[1] == q implies n == 7 };
    ensures n == 7 by {
        let w = obtain(exists (r: int32**) { r[1] == q });
        instantiate(forall (r: int32**) { r[1] == q implies n == 7 }, w);
        close();
    }
}

theorem chosen_pointer(p: int32*, q: int32*, a: int32, n: int32) {
    requires (if a == 0 { p } else { q }) == q;
    requires forall (i: int32) { (if i == 0 { p } else { q }) == q implies n == 7 };
    ensures n == 7 by {
        instantiate(forall (i: int32) {
            (if i == 0 { p } else { q }) == q implies n == 7
        }, a);
        close();
    }
}
```

```expect
pass
```
