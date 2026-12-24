# An opened datatype quantifier replaces its variable inside a sequence

One tag has the flag `z`. That says nothing about the others, but `intro` and
`obtain` used to keep the bound variable inside `[flag(t)]`, so the opened
fact and the opened goal were the same equation.

```click
spec enum Tag { Zero, One, }

function flag(t: Tag) -> Bool {
    match t { Tag::Zero => false, Tag::One => true, }
}

theorem every_tag_has_the_flag(z: Bool) {
    requires exists (t: Tag) { [flag(t)] == [z] };
    ensures forall (t: Tag) { [flag(t)] == [z] } by {
        let w = obtain(exists (t: Tag) { [flag(t)] == [z] });
        intro() { close(); }
    }
}
```

```expect
fail: goal: [flag(t)] == [z]
```
