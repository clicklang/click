# Post-return logical splits share one continuation

```c filename=mixed.c
int id(int x, int y) { return x; }
```

```click
verifying "mixed.c";

resource cell() { field model: int32; }

int32 id(int32 x, int32 y) {
    owns r: cell();
    requires x == 0 or x == 1 or x == 2;
    ensures result == x;
} by {
    step();
    cases ensuring { fact result == x; } {
        x == 0 => {
            unfold(r);
            if y == 2 {
                finish();
                fold(r);
                close();
            } else {}
            fold(r);
        },
        x == 1 => { finish(); close(); },
        x == 2 => { observe(r); }
    }
    have result == x;
    if y == 1 {
        cases {
            x == 0 => { finish(); close(); },
            x == 1 => {},
            x == 2 => {}
        }
    } else {}
    have result == x;
    close();
}
```

```expect
pass
```
