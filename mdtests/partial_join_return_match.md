# Returned constructor arms share the suffix across nested exits

```c filename=choice.c
int id(int x) { return x; }
```

```click
verifying "choice.c";

spec enum Choice { Stop, Keep(int32), Other }
resource choice() { field model: Choice; }
resource cell() { field model: int32; }

int32 id(int32 x) {
    owns c: choice();
    owns r: cell();
    requires x == 0 or x != 0;
    ensures result == x;
} by {
    step();
    match c.model ensuring { fact result == x; } {
        Choice::Other => { observe(r); },
        Choice::Stop => { finish(); close(); },
        Choice::Keep(k) => {
            have c.model == Choice::Keep(k);
            unfold(r);
            cases {
                x == 0 => { finish(); fold(r); close(); },
                x != 0 => {}
            }
            fold(r);
        },
    }
    have result == x;
    close();
}
```

```expect
pass
```
