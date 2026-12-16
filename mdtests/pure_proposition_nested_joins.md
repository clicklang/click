# Mixed proposition splits keep only live arms in the continuation

The three-way split has a private exit, an arm with a nested private exit,
and an arm with a constructor binding. The final proof needs the fact
shared by all the surviving paths.

```click
spec enum Item { Stop, Value(int32) }
function identity(n: int32) -> int32 { n }

theorem mixed(n: int32, item: Item) {
    requires n == 0 or n == 1 or n == 2;
    ensures identity(n) == n by {
        cases {
            n == 0 => { finish(); reveal(identity(n)); close(); },
            n == 1 => {
                if item == Item::Stop {
                    finish();
                    reveal(identity(n));
                    close();
                } else {}
                have identity(n) == n by { reveal(identity(n)); close(); }
            },
            n == 2 => {
                match item {
                    Item::Value(k) => {
                        have item == Item::Value(k) by close();
                        have identity(n) == n by { reveal(identity(n)); close(); }
                    },
                    Item::Stop => { finish(); reveal(identity(n)); close(); },
                }
            },
        }
        deduce(identity(n) == n);
    }
}
```

```expect
pass
```
