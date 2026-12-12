# A proposition match joins its continuing constructors

The first arm proves the enclosing proposition. The other two carry their
shared fact to a single continuation. Constructor field names stay in the
arms.

```click
spec enum Item { Stop, Scalar(int32), Empty }
function value(item: Item) -> int32 {
    match item { Item::Stop => 0, Item::Scalar(field) => 0, Item::Empty => 0 }
}
theorem via_match(item: Item) {
    ensures value(item) == 0 by {
        match item {
            Item::Stop => {
                finish();
                rewrite(item, Item::Stop);
                reveal(value(Item::Stop));
                close();
            },
            Item::Scalar(field) => {
                rewrite(item, Item::Scalar(field));
                have value(item) == 0 by {
                    rewrite(item, Item::Scalar(field));
                    reveal(value(Item::Scalar(field)));
                    close();
                }
            },
            Item::Empty => {
                rewrite(item, Item::Empty);
                have value(item) == 0 by {
                    rewrite(item, Item::Empty);
                    reveal(value(Item::Empty));
                    close();
                }
            },
        }
        deduce(value(item) == 0);
    }
}
theorem sole_constructor(item: Item) {
    ensures item == item by {
        match item {
            Item::Stop => { finish(); close(); }
            Item::Scalar(field) => { finish(); close(); }
            Item::Empty => { }
        }
        deduce(item == Item::Empty);
    }
}
```
```expect
pass
```
