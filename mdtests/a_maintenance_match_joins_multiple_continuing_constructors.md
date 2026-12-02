# A maintenance match can finish one constructor and join its siblings

The first constructor proves the iteration privately. The other constructors
establish the interface and share the proof of the decrement.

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
                Choice::First => {
                    finish();
                    step();
                },
                Choice::Second => {},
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
