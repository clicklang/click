# A proof split with one checked path can continue after return

```c filename=decided_return_split.c
int check(int x) { return x; }
```

```click
verifying "decided_return_split.c";

spec enum Choice { First }
resource choice() { field model: Choice; }

int check(int x) {
    requires x == 0;
    owns c: choice();
    ensures result == 0;
} by {
    step();
    if x == 0 {
        unfold(c);
        fold(c);
    } else {}
    cases {
        x == 0 => {
            unfold(c);
            fold(c);
        }
        x != 0 => {}
    }
    match c.model {
        Choice::First => {
            unfold(c);
            fold(c);
        },
    }
    close();
}
```

```expect
pass
```
