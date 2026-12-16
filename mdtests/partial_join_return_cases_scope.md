# A local cases split stays inside its returned resource scope

```c filename=mixed.c
int id(int x) { return x; }
```

```click
verifying "mixed.c";

resource cell() { field model: int32; }

int32 id(int32 x) {
    owns r: cell();
    requires x == 0 or x == 1 or x == 2;
    ensures result == x;
} by {
    step();
    cases ensuring { fact result == x; } {
        x == 0 => {
            with(r) {
                cases {
                    x == 0 => { have x == 0; },
                    x == 1 => {},
                    x == 2 => {}
                }
            }
        },
        x == 1 => { finish(); close(); },
        x == 2 => { observe(r); }
    }
    have result == x;
    close();
}
```

```expect
pass
```
