# A C binder shadows a datatype parameter

A quantifier, range or fold binder of a C type binds its name's uses, even
where the enclosing theorem or predicate has a datatype parameter of the
same name. After the binder's body the name is the parameter again.
`a_quantifier_does_not_read_a_shadowed_datatype_parameter.md` and
`a_fold_does_not_read_a_shadowed_datatype_parameter.md` are the refused
counterparts.

```click
spec enum Pair {
    Empty,
    Both(int32, int32),
}

theorem quantified_uses_are_the_binder(x: Pair, y: Pair) {
    requires x == y;
    ensures exists (x: uint8) { x == 3u8 } and x == y by {
        have exists (x: uint8) { x == 3u8 } by {
            witness(3u8);
            close();
        }
        close();
    }
}

theorem range_uses_are_the_item(x: Pair, y: Pair) {
    requires x == y;
    ensures (0..3).all(|x| { x < 3 }) and x == y by {
        close();
    }
}

theorem fold_uses_are_the_accumulator_and_item(x: Pair, y: Pair) {
    requires x == y;
    ensures (0..3).fold(0, |x, y| { if x == y { 1 } else { 0 } }) == 0 by {
        close();
    }
}
```

```expect
pass
```
