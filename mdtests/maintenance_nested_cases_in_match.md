# A nested split finishes the middle constructor of a maintenance match

Both cases prove the iteration. The first and last constructors share
the same continuation and prove its interface.

```c filename=wide_maintenance_match.c
int count_down(int n, int *p) {
    while (n > 0) {
        n--;
    }
    return n;
}
```

```click
verifying "wide_maintenance_match.c";

spec enum Choice { First, Second, Third }
resource choice(p: int32*) {
    field model: Choice;
    owns p[0..1];
}

int32 count_down(int32 n, int32* p) {
    requires n >= 0;
    owns c: choice(p);
    ensures result == 0;
} by {
    loop {
        owns c: choice(p);
        invariant n >= 0;
        decreases n;
        maintain by {
            match c.model ensuring { fact n > 0; } {
                Choice::First => {},
                Choice::Second => {
                    have n == 1 or n != 1;
                    cases {
                        n == 1 => { finish(); step(); }
                        n != 1 => { finish(); step(); }
                    }
                },
                Choice::Third => {},
            }
            have n > 0 by close();
            step();
        }
    }
    step();
    close();
}
```

```expect
pass
```
