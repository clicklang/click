# A structural induction proof can join matches with explicit facts

The first match is unrelated to induction and precedes the declaration.
The second uses the hypothesis on the recursive field and exports the
copy equation about the original chain to the continuation.

```click
spec enum Chain { Nil, Link(Chain) }
spec enum Side { Left, Right }

function copy_chain(xs: Chain) -> Chain decreases xs {
    match xs {
        Chain::Nil => Chain::Nil,
        Chain::Link(tail) => Chain::Link(copy_chain(tail)),
    }
}

theorem joined_copy(xs: Chain, s: Side, n: int32) {
    requires n > 0;
    ensures copy_chain(xs) == xs by {
        match s ensuring { fact n >= 0; } {
            Side::Left => { close(); }
            Side::Right => { close(); }
        }
        let ih = induct(xs);
        match xs ensuring { fact copy_chain(xs) == xs; } {
            Chain::Nil => {
                rewrite(xs, Chain::Nil);
                reveal(copy_chain(Chain::Nil));
                close();
            }
            Chain::Link(tail) => {
                apply(ih(tail));
                rewrite(xs, Chain::Link(tail));
                reveal(copy_chain(Chain::Link(tail)));
                rewrite(copy_chain(Chain::Link(tail)), Chain::Link(copy_chain(tail)));
                rewrite(copy_chain(tail), tail);
                close();
            }
        }
        close();
    }
}
```

```expect
pass
```
