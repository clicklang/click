# A quantifier opens inside sequences of any element type

`obtain`, `instantiate`, `witness` and `intro` replace a datatype or pointer
variable inside a sequence of `Bool` or pointer elements, as they do inside
one of integers. The false neighbors are
`mdtests/an_opened_pointer_quantifier_replaces_its_variable_inside_a_sequence.md`
and
`mdtests/an_opened_datatype_quantifier_replaces_its_variable_inside_a_sequence.md`.

```click
spec enum Tag { Zero, One, }

function flag(t: Tag) -> Bool {
    match t { Tag::Zero => false, Tag::One => true, }
}

theorem pointer_guard_at_a_stated_pointer(p: int32*, a: int32*) {
    requires [a] == [p];
    requires forall (r: int32*) { [r] == [p] implies r == p };
    ensures a == p by {
        instantiate(forall (r: int32*) { [r] == [p] implies r == p }, a);
        close();
    }
}

theorem datatype_guard_at_the_obtained_tag(z: Bool) {
    requires exists (t: Tag) { [flag(t)] ++ [z] == [z, z] };
    requires forall (t: Tag) { [flag(t)] ++ [z] == [z, z] implies t == Tag::Zero };
    ensures exists (t: Tag) { [flag(t)] ++ [z] == [z, z] and t == Tag::Zero } by {
        let w = obtain(exists (t: Tag) { [flag(t)] ++ [z] == [z, z] });
        instantiate(forall (t: Tag) {
            [flag(t)] ++ [z] == [z, z] implies t == Tag::Zero
        }, w);
        witness(w);
        close();
    }
}

theorem reflexive_at_every_tag() {
    ensures forall (t: Tag) { [flag(t)] == [flag(t)] } by {
        intro() { close(); }
    }
}
```

```expect
pass
```
