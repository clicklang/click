# An interface is owed only by the arms that rejoin

The finishing arm proves the enclosing proposition. The continuing arms
prove the interface and the continuation can use it.

```click
theorem via_if(n: int32) {
    requires n == 0 or n == 1;
    ensures n >= 0 by {
        if n == 0 ensuring { fact n == 1; } then {
            finish();
            close();
        } else {
            close();
        }
        close() using { n == 1; };
    }
}

theorem via_cases(n: int32) {
    requires n == 0 or n == 1 or n == 2;
    ensures n >= 0 by {
        cases ensuring { fact n != 0; } {
            n == 0 => { finish(); close(); },
            n == 1 => { close(); },
            n == 2 => { close(); },
        }
        have n != 0 by close();
        close();
    }
}

spec enum Item { Stop, Continue(int32) }
predicate continues(item: Item) {
    match item { Item::Stop => false, Item::Continue(value) => true }
}
theorem via_match(item: Item) {
    ensures item == item by {
        match item ensuring { fact continues(item); } {
            Item::Stop => { finish(); close(); },
            Item::Continue(value) => {
                rewrite(item, Item::Continue(value));
                unfold(continues(Item::Continue(value)));
                close();
            },
        }
        close() using { continues(item); };
    }
}
```
```expect
pass
```
